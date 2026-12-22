import XBlue.Lower.Netlist
/-! Small kernel-checked regressions for edge-committed arrays. These examples
exercise rule semantics and compiler correspondence without native evaluation. -/
namespace XBlue.ArrayRegression

private def S : Sig := {
  regs := [], wires := [16], inps := [], arrs := [(2, 16), (2, 16)] }
private def a : Mem S.arrs (2, 16) := .here
private def b : Mem S.arrs (2, 16) := .there .here
private def initial : State S := {
  regs := .nil, wires := .cons 0 .nil
  arrs := .cons 0x4444333322221111#64 (.cons 0 .nil) }

private def port (dst : Mem S.arrs (2, 16)) (row : BitVec 2)
    (data : BitVec 16) (mask : Option (BitVec 2) := none) : ArrayWrite S := {
  shape := ⟨2,16,4,8⟩, dst := dst, idx := .const row, data := .const data
  mask := mask.map Expr.const }
private def write (name : String) (dst : Mem S.arrs (2, 16))
    (row : BitVec 2) (data : BitVec 16) (mask : Option (BitVec 2) := none) : Sched S :=
  .rule name {arrayWrites := [port dst row data mask]}
private def readA : Sched S := .rule "read" {
  writes := [{w := 16, dst := .wire .here, val := .aread (.arr a) (.const 0#2)}] }
private def word (s : State S) (dst : Mem S.arrs (2, 16)) (row : BitVec 2) : BitVec 16 :=
  XBlue.Memory.readVal (aw := 2) (dw := 16) (s.next.get dst) row

/-- A chained read sees cycle-start memory, while edge state includes the write. -/
theorem chained_read_is_old :
    ((write "write" a 0 0xabcd ≫ readA).run .nil initial).wires.get .here = 0x1111#16 := by
  decide

theorem chained_write_commits :
    word ((write "write" a 0 0xabcd ≫ readA).run .nil initial) a 0 = 0xabcd#16 := by
  decide

/-- Later enabled ports win on the same word; source order matters. -/
theorem later_port_wins :
    word ((write "first" a 0 0xabcd ≫ write "last" a 0 0x1234).run .nil initial) a 0 = 0x1234#16 := by
  decide

theorem reversing_ports_reverses_priority :
    word ((write "last" a 0 0x1234 ≫ write "first" a 0 0xabcd).run .nil initial) a 0 = 0xabcd#16 := by
  decide

private def masked : Sched S := .rule "two_masked_ports" {
  arrayWrites := [port a 0 0xabcd (some 1), port a 0 0x1234 (some 2)] }

/-- A later masked port preserves the earlier port's other byte. -/
theorem masked_ports_preserve_earlier_bytes : word (masked.run .nil initial) a 0 = 0x12cd#16 := by
  decide

theorem chained_masked_ports_preserve_earlier_bytes :
    word ((write "low" a 0 0xabcd (some 1) ≫ write "high" a 0 0x1234 (some 2)).run .nil initial)
      a 0 = 0x12cd#16 := by
  decide

/-- Writes to distinct rows retain untouched rows as well. -/
theorem separate_rows :
    ((write "row0" a 0 0xabcd ≫ write "row3" a 3 0xbeef).run .nil initial).next.get a =
      0xbeef33332222abcd#64 := by
  decide

theorem disabled_rule :
    (Action.step {guard := .const 0, arrayWrites := [port a 0 0xabcd]} .nil initial).next.get a =
      initial.next.get a := by
  decide

theorem disabled_port :
    (Action.step {arrayWrites := [{port a 0 0xabcd with en := .const 0}]} .nil initial).next.get a =
      initial.next.get a := by
  decide

/-- Parallel footprints are per array, even when two ports use different rows. -/
theorem same_array_parallel_rejected :
    ¬ (write "row0" a 0 0xabcd ∥ write "row3" a 3 0xbeef).WF := by
  intro h
  exact h.2.2.2.2 0 (by decide)

theorem distinct_arrays_parallel_allowed :
    (write "arrayA" a 0 0xabcd ∥ write "arrayB" b 0 0xbeef).WF := by
  simp only [Sched.WF, Sched.regFp, Sched.wireFp, Sched.arrFp, write,
    List.any_cons, List.any_nil, Bool.or_false, a, b, port, Mem.idx]
  simp

theorem distinct_arrays_parallel_commit :
    let s := (write "arrayA" a 0 0xabcd ∥ write "arrayB" b 0 0xbeef).run .nil initial
    word s a 0 = 0xabcd#16 ∧ word s b 0 = 0xbeef#16 := by
  decide

/-- The actual compiled netlist has exactly the same masked-port behavior. -/
theorem compiled_masked_ports :
    word ((compile masked).eval
      (initial.regs.append ((.nil : Env S.inps).append
        (initial.wires.append (initial.arrs.reindex arrayWidth))))) a 0 = 0x12cd#16 := by
  exact (congrArg (fun s : State S => word s a 0)
    (compile_correct masked initial.regs (.nil : Env S.inps) initial.wires initial.arrs)).trans
      masked_ports_preserve_earlier_bytes

end XBlue.ArrayRegression

namespace XBlue.ArrayGeometryRegression
/-- Three physical words, two address bits, four three-bit mask lanes. -/
private def S : Sig := {
  regs := [], wires := [], inps := [], arrs := [⟨2,12,3,3⟩] }
private def initial : State S := { regs := .nil, wires := .nil, arrs := .cons 0 .nil }
private def port (row : BitVec 2) (value : BitVec 12) (mask : BitVec 4) : Action S := {
  arrayWrites := [{
    shape := ⟨2,12,3,3⟩
    dst := .here
    idx := .const row
    data := .const value
    mask := some (.const mask) }] }

theorem exact_physical_width : arrayWidth (⟨2,12,3,3⟩ : ArrayShape) = 36 := by decide

theorem last_word_and_lane_mask :
    ((port 2 0xabc 5).step .nil initial).next.get .here = 0x084000000#36 := by decide

theorem out_of_range_write_is_ignored :
    ((port 3 0xfff 15).step .nil initial).next.get .here = 0#36 := by decide

theorem out_of_range_read_is_zero :
    XBlue.Memory.readVal (aw := 2) (dw := 12) (0xfffffffff#36) 3 = 0#12 := by decide

theorem compiled_geometry :
    (compile (.rule "write" (port 2 0xabc 5))).eval
      (initial.regs.append ((.nil : Env S.inps).append
        (initial.wires.append (initial.arrs.reindex arrayWidth)))) =
      (port 2 0xabc 5).step .nil initial :=
  compile_correct _ _ _ _ _
end XBlue.ArrayGeometryRegression
