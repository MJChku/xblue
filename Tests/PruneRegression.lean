import XBlue.Prune
namespace XBlue.Prune.Regression

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev shape : ArrayShape := ⟨2,389,4,8⟩
def sig : Sig := ⟨[389,8],[50,389],[389,2,1],[shape]⟩

def fields (e : RExpr sig 389) : RExpr sig 25 :=
  .concat (.slice e 164 157)
    (.concat (.slice e 222 217) (.concat (.slice e 336 329) (.slice e 341 339)))

/-- Full uops in both scalar and masked array storage, plus dead scalar state
and a dead wire. Two array ports test ordering; the second is lane-masked. -/
def design : Design sig where
  regNames := .cons "uop" (.cons "unused" .nil)
  wireNames := .cons "output" (.cons "unused_wire" .nil)
  inpNames := .cons "uop_in" (.cons "address" (.cons "enable" .nil))
  arrNames := .cons "uops" .nil
  outputs := [⟨50,.here⟩]
  reset := .cons 0 (.cons 0 .nil)
  wireInit := .cons 0 (.cons 0 .nil)
  sched := .rule "observe"
      { writes := [⟨50,.wire .here,
          .concat (fields (.var (.reg .here)))
            (fields (.readArray (shape := shape) .here (.var (.inp (.there .here)))) )⟩] } ≫
    .rule "write"
      { writes := [⟨389,.reg .here,.var (.inp .here)⟩,
          ⟨8,.reg (.there .here),.slice (.var (.inp .here)) 7 0⟩,
          ⟨389,.wire (.there .here),.var (.inp .here)⟩]
        arrayWrites := [
          ⟨shape,.here,.var (.inp (.there (.there .here))),.var (.inp (.there .here)),.var (.inp .here),none⟩,
          ⟨shape,.here,.var (.inp (.there (.there .here))),.var (.inp (.there .here)),.notOp (.var (.inp .here)),some (.const (BitVec.ofNat 49 (2^19+2^41+2^48)))⟩] }

def live := close design.sched 16 (roots design)

#eval do
  unless decide (Valid live design) do throw (IO.userError "closure did not converge")
  for (kind,index,width,expected) in [(0,0,389,25),(0,1,8,0),(1,1,389,0),(2,0,389,25)] do
    let count := (wanted live kind index width).card
    unless count == expected do
      throw (IO.userError s!"unexpected live width {kind}/{index}: {count} != {expected}")
  IO.println "prune regression: 389 → 25 scalar bits; 389 → 25 array data fields; dead register/wire → 0"

example (inputs : Nat → Env sig.inps) (n : Nat) :
    let original := execution design inputs n
    let pruned := execution (run design) inputs n
    ((run design).cycle (inputs n) pruned.regs pruned.next).wires.get .here =
      (design.cycle (inputs n) original.regs original.next).wires.get .here :=
  outputs_equal design inputs n ⟨50,.here⟩ (by simp [design])

end XBlue.Prune.Regression
