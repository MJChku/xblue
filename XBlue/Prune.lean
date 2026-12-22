import Mathlib.Data.Finset.Union
import XBlue.Prune.Arrays
import XBlue.Prune.Fast
import XBlue.Lower
namespace XBlue.Prune
variable {S : Sig}

abbrev Live := Finset Key

local infixl:65 " ⊔ₚ " => join

def wanted (l : Live) (kind index width : Nat) : Bits :=
  (Finset.range width).filter (fun bit => (kind,index,bit) ∈ l)

def wantedSparse (l : Live) (kind index width : Nat) : Bits :=
  (l.filter (fun k => k.1 = kind ∧ k.2.1 = index ∧ k.2.2 < width)).image (fun k => k.2.2)

/-- The executable traverses the sparse live set rather than searching that
set once per physical register bit. The compiler rewrite itself is proved. -/
@[csimp] theorem wanted_sparse : @wanted = @wantedSparse := by
  funext l kind index width
  apply Finset.ext
  intro bit
  simp only [wanted,wantedSparse,Finset.mem_filter,Finset.mem_range,Finset.mem_image]
  constructor
  · rintro ⟨valid,live⟩
    exact ⟨(kind,index,bit),⟨live,rfl,rfl,valid⟩,rfl⟩
  · rintro ⟨⟨k,i,b⟩,⟨live,hk,hi,valid⟩,hb⟩
    dsimp only at hk hi hb valid
    subst k; subst i; subst b
    exact ⟨valid,live⟩

def dstBits (l : Live) {w : Nat} : Dst S w → Bits
  | .reg m => wanted l 0 m.idx w
  | .wire m => wanted l 1 m.idx w

/-- Arrays use word-relative bit keys, shared by every address. -/
def source : VarDeps (Src S)
  | _, .reg m, d => d.image (fun b => (0,m.idx,b))
  | _, .wire m, d => d.image (fun b => (1,m.idx,b))
  | _, .inp _, _ => ∅
  | _, @Src.arr _ shape m, d => d.image (fun b => (2,m.idx,b % shape.2))

def genericWords : WordDeps (Src S) := fun aw dw mw memory d =>
  (Finset.range (2^aw)).biUnion (fun i => source mw memory (readAtBits dw mw d i))

/-- A normal array read demands word fields directly, without enumerating all
physical words. The fallback also covers packed values used as memories. -/
def wordSource : WordDeps (Src S) := fun aw dw mw memory d =>
  match memory with
  | .arr (shape := shape) m =>
      if dw = shape.2 then (d ∩ Finset.range dw).image (fun bit => (2,m.idx,bit))
      else genericWords aw dw mw memory d
  | other => genericWords aw dw _ other d

def reads {w : Nat} (e : RExpr S w) (d : Bits) := deps source wordSource e d
def allReads {w : Nat} (e : RExpr S w) := reads e (Finset.range w)

def arrayReads (l : Live) (w : ArrayWrite S) : Live :=
  allReads w.en ⊔ₚ allReads w.idx ⊔ₚ reads w.data (wanted l 2 w.dst.idx w.shape.2) ⊔ₚ
    (w.mask.map allReads).getD ∅

def actionReads (l : Live) (a : Action S) : Live :=
  allReads a.guard ⊔ₚ
    (a.writes.foldl (fun r w => r ⊔ₚ reads w.val (dstBits l w.dst)) ∅) ⊔ₚ
    (a.arrayWrites.foldl (fun r w => r ⊔ₚ arrayReads l w) ∅)

def requirements (l : Live) : Sched S → Live
  | .skip => ∅
  | .rule _ a => actionReads l a
  | .seq a b | .par a b => requirements l a ⊔ₚ requirements l b

def roots (d : Design S) : Live :=
  d.outputs.foldl (fun l o => l ⊔ₚ (Finset.range o.1).image (fun b => (1,o.2.idx,b))) ∅

/-- Ascending cone closure. The final certificate is checked independently;
exhausting fuel falls back to the input design, never an unchecked rewrite. -/
def close (s : Sched S) : Nat → Live → Live
  | 0, l => l
  | n+1, l =>
      let next := l ⊔ₚ requirements l s
      if next.card = l.card then l else close s n next

def Valid (l : Live) (d : Design S) : Prop :=
  roots d ⊆ l ∧ requirements l d.sched ⊆ l

instance (l : Live) (d : Design S) : Decidable (Valid l d) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Mask constants are constructed by bits, avoiding any host integer bound. -/
def mask (d : Bits) : (w : Nat) → BitVec w
  | 0 => 0
  | n+1 => BitVec.cons (decide (n ∈ d)) (mask d n)

theorem mask_bit (d : Bits) (w i : Nat) :
    (mask d w).getLsbD i = decide (i < w ∧ i ∈ d) := by
  induction w with
  | zero => simp [mask]
  | succ n ih =>
    simp only [mask, BitVec.getLsbD_cons]
    split
    · rename_i h; subst i; simp
    · rename_i different
      rw [ih]
      have valid : i < n ↔ i < n+1 := by omega
      simp only [valid]

def maskExpr {w : Nat} (d : Bits) (e : RExpr S w) : RExpr S w :=
  if d = ∅ then .const 0 else
    if d = Finset.range w then e else .binop .and e (.const (mask d w))

theorem maskExpr_agree {w : Nat} (d : Bits) (e : RExpr S w)
    (σ : ∀ w, Src S w → BitVec w) : Agree d ((maskExpr d e).eval σ) (e.eval σ) := by
  unfold maskExpr
  split
  · rename_i empty; subst d; intro i hi; simp at hi
  · split
    · exact Agree.refl _ _
    · intro i hi
      by_cases valid : i < w
      · simp [Expr.eval, Expr.binVal, mask_bit,hi,valid]
      · simp [BitVec.getLsbD_of_ge, Nat.le_of_not_gt valid]

def arrayWrite (l : Live) (w : ArrayWrite S) : ArrayWrite S :=
  { w with data := maskExpr (wanted l 2 w.dst.idx w.shape.2) w.data }

def action (l : Live) (a : Action S) : Action S :=
  { a with writes := a.writes.map (fun w => { w with val := maskExpr (dstBits l w.dst) w.val })
           arrayWrites := a.arrayWrites.map (arrayWrite l) }

def schedule (l : Live) : Sched S → Sched S
  | .skip => .skip
  | .rule n a => .rule n (action l a)
  | .seq a b => .seq (schedule l a) (schedule l b)
  | .par a b => .par (schedule l a) (schedule l b)

def apply (l : Live) (d : Design S) : Design S := { d with sched := schedule l d.sched }

/-- A total, certificate-checked pass over the rule design. Typed public and
internal indices stay stable. Dead fields become constants, so normal lowering
and constant propagation can erase their physical storage. -/
def checked (l : Live) (d : Design S) : Design S :=
  if Valid l d then apply l d else d

def run (d : Design S) (fuel : Nat := 256) : Design S :=
  checked (close d.sched fuel (roots d)) d

def EnvAgree {ws : List Nat} (p : Nat → Nat → Bits) (x y : Env ws) : Prop :=
  ∀ w (m : Mem ws w), Agree (p m.idx w) (x.get m) (y.get m)

theorem EnvAgree.set {ws : List Nat} {p : Nat → Nat → Bits} {x y : Env ws}
    (h : EnvAgree p x y) {w : Nat} (m : Mem ws w) {a b : BitVec w}
    (hab : Agree (p m.idx w) a b) : EnvAgree p (x.set m a) (y.set m b) := by
  induction m generalizing p with
  | here =>
    cases x; cases y
    intro v q
    cases q with
    | here => exact hab
    | there q => exact h _ (.there q)
  | there m ih =>
    cases x with | cons a x =>
     cases y with | cons b y =>
      intro v q
      cases q with
      | here => exact h _ .here
      | there q => exact ih (p := fun i w => p (i+1) w) (fun w m => h w (.there m)) hab _ q

def ArrayAgree {ss : List ArrayShape} (p : Nat → ArrayShape → Bits) (x y : Arrays ss) : Prop :=
  ∀ shape (m : Mem ss shape), FieldAgree (p m.idx shape) shape.2 (x.get m) (y.get m)

theorem ArrayAgree.set {ss : List ArrayShape} {p : Nat → ArrayShape → Bits} {x y : Arrays ss}
    (h : ArrayAgree p x y) {shape : ArrayShape} (m : Mem ss shape) {a b : ArrayValue shape}
    (hab : FieldAgree (p m.idx shape) shape.2 a b) : ArrayAgree p (x.set m a) (y.set m b) := by
  induction m generalizing p with
  | here =>
    cases x; cases y
    intro v q
    cases q with
    | here => exact hab
    | there q => exact h _ (.there q)
  | there m ih =>
    cases x with | cons a x =>
     cases y with | cons b y =>
      intro v q
      cases q with
      | here => exact h _ .here
      | there q => exact ih (p := fun i w => p (i+1) w) (fun w m => h w (.there m)) hab _ q

def arrayFields (l : Live) (index : Nat) (shape : ArrayShape) : Bits := wanted l 2 index shape.2

structure Related (l : Live) (x y : State S) : Prop where
  regs : EnvAgree (wanted l 0) x.regs y.regs
  wires : EnvAgree (wanted l 1) x.wires y.wires
  arrs : ArrayAgree (arrayFields l) x.arrs y.arrs
  next : ArrayAgree (arrayFields l) x.next y.next

theorem Related.refl (l : Live) (x : State S) : Related l x x :=
  ⟨fun _ _ => Agree.refl _ _, fun _ _ => Agree.refl _ _, fun _ _ => FieldAgree.refl _ _ _,fun _ _ => FieldAgree.refl _ _ _⟩

theorem Related.read {l : Live} {x y : State S} (h : Related l x y)
    (inp : Env S.inps) (w : Nat) (v : Src S w) (b : Bits)
    (sub : source w v b ⊆ l) : Agree b (x.read inp w v) (y.read inp w v) := by
  cases v with
  | inp m => exact Agree.refl _ _
  | @arr shape m =>
    intro i hi
    by_cases valid : i < arrayWidth shape
    · have positive : 0 < shape.2 := by
        by_contra hn
        have zero : shape.2 = 0 := by omega
        simp [arrayWidth,XBlue.Memory.packedWidth,zero] at valid
      exact h.arrs shape m i valid (Finset.mem_filter.mpr ⟨
        Finset.mem_range.mpr (Nat.mod_lt i positive),
        sub (Finset.mem_image.mpr ⟨i,hi,rfl⟩)⟩)
    · simp [State.read,BitVec.getLsbD_of_ge, Nat.le_of_not_gt valid]
  | reg m | wire m =>
    intro i hi
    by_cases valid : i < w
    · first
      | exact h.regs _ m i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr valid,
          sub (Finset.mem_image.mpr ⟨i,hi,rfl⟩)⟩)
      | exact h.wires _ m i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr valid,
          sub (Finset.mem_image.mpr ⟨i,hi,rfl⟩)⟩)
    · simp [BitVec.getLsbD_of_ge, Nat.le_of_not_gt valid]

theorem Related.genericWord {l : Live} {x y : State S} (h : Related l x y)
    (inp : Env S.inps) {aw dw mw : Nat} (memory : Src S mw) (index : BitVec aw) (d : Bits)
    (sub : genericWords aw dw mw memory d ⊆ l) :
    Agree d (XBlue.Memory.readVal (dw := dw) (x.read inp mw memory) index)
      (XBlue.Memory.readVal (dw := dw) (y.read inp mw memory) index) := by
  apply agree_read index d
  apply h.read inp mw memory
  intro k hk
  exact sub (Finset.mem_biUnion.mpr ⟨index.toNat,Finset.mem_range.mpr index.isLt,hk⟩)

theorem Related.word {l : Live} {x y : State S} (h : Related l x y)
    (inp : Env S.inps) {aw dw mw : Nat} (memory : Src S mw) (index : BitVec aw) (d : Bits)
    (sub : wordSource aw dw mw memory d ⊆ l) :
    Agree d (XBlue.Memory.readVal (dw := dw) (x.read inp mw memory) index)
      (XBlue.Memory.readVal (dw := dw) (y.read inp mw memory) index) := by
  cases memory with
  | reg m => exact h.genericWord inp (.reg m) index d sub
  | wire m => exact h.genericWord inp (.wire m) index d sub
  | inp m => exact h.genericWord inp (.inp m) index d sub
  | @arr shape m =>
    change (if dw = shape.2 then (d ∩ Finset.range dw).image (fun bit => (2,m.idx,bit))
      else genericWords aw dw _ (.arr m) d) ⊆ l at sub
    by_cases same : dw = shape.2
    · rw [if_pos same] at sub
      subst dw
      intro i hi
      simp only [XBlue.Memory.readVal,BitVec.getLsbD_extractLsb',XBlue.Memory.offsetVal_toNat]
      by_cases valid : i < shape.2
      · by_cases packed : index.toNat*shape.2+i < arrayWidth shape
        · have field : (index.toNat*shape.2+i) % shape.2 = i := by
            simp [Nat.add_mod,Nat.mul_mod_left,Nat.mod_eq_of_lt valid]
          have live : i ∈ wanted l 2 m.idx shape.2 := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr valid,sub (Finset.mem_image.mpr ⟨i,by simp [hi,valid],rfl⟩)⟩
          simp only [State.read]
          rw [h.arrs shape m _ packed (by simpa only [field,arrayFields] using live)]
        · simp [State.read,BitVec.getLsbD_of_ge,Nat.le_of_not_gt packed]
      · simp [valid]
    · rw [if_neg same] at sub
      exact h.genericWord inp (.arr m) index d sub

theorem Related.eval {l : Live} {x y : State S} (h : Related l x y)
    (inp : Env S.inps) {w : Nat} (e : RExpr S w) (b : Bits) (sub : reads e b ⊆ l) :
    Agree b (e.eval (x.read inp)) (e.eval (y.read inp)) :=
  deps_correct source wordSource _ _ e b (fun o hd => by
    cases o with
    | bits v d => exact h.read inp _ v d (hd.trans sub)
    | word memory index d => exact h.word inp memory index d (hd.trans sub))

theorem Related.write {l : Live} {x y : State S} (h : Related l x y)
    {w : Nat} (d : Dst S w) {a b : BitVec w} (hab : Agree (dstBits l d) a b) :
    Related l (x.write d a) (y.write d b) := by
  cases d with
  | reg m => exact ⟨h.regs.set m hab,h.wires,h.arrs,h.next⟩
  | wire m => exact ⟨h.regs,h.wires.set m hab,h.arrs,h.next⟩

private theorem fold_union_member {α : Type} (f : α → Live) (xs : List α)
    (x : α) (hx : x ∈ xs) (base : Live) : f x ⊆ xs.foldl (fun r a => r ⊔ₚ f a) base := by
  induction xs generalizing base with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · have grow : ∀ (ys : List α) (b : Live), b ⊆ ys.foldl (fun r a => r ⊔ₚ f a) b := by
        intro ys; induction ys with
        | nil => exact fun _ => Finset.Subset.refl _
        | cons a ys ih => exact fun b => Finset.subset_union_left.trans (ih _)
      exact Finset.subset_union_right.trans (grow xs _)
    · exact ih hx _

private theorem action_guard {l : Live} {a : Action S} (h : actionReads l a ⊆ l) :
    allReads a.guard ⊆ l :=
  (Finset.subset_union_left.trans Finset.subset_union_left).trans h

private theorem action_write {l : Live} {a : Action S} (h : actionReads l a ⊆ l)
    (w : Write S) (hw : w ∈ a.writes) : reads w.val (dstBits l w.dst) ⊆ l :=
  (fold_union_member (fun w : Write S => reads w.val (dstBits l w.dst)) _ w hw ∅).trans
    ((Finset.subset_union_right.trans Finset.subset_union_left).trans h)

private theorem action_array {l : Live} {a : Action S} (h : actionReads l a ⊆ l)
    (w : ArrayWrite S) (hw : w ∈ a.arrayWrites) : arrayReads l w ⊆ l :=
  (fold_union_member (arrayReads l) _ w hw ∅).trans (Finset.subset_union_right.trans h)

theorem writes_correct (l : Live) (inp : Env S.inps) (pre pre' : State S)
    (hp : Related l pre pre') (c : Bool) (ws : List (Write S))
    (closed : ∀ w ∈ ws, reads w.val (dstBits l w.dst) ⊆ l)
    (x y : State S) (h : Related l x y) :
    Related l (writesIf c pre inp ws x)
      (writesIf c pre' inp (ws.map (fun w => { w with val := maskExpr (dstBits l w.dst) w.val })) y) := by
  induction ws generalizing x y with
  | nil => exact h
  | cons w ws ih =>
    apply ih (fun w hw => closed w (List.mem_cons_of_mem _ hw))
    apply h.write
    cases c with
    | false => cases w.dst <;> first | exact h.regs _ _ | exact h.wires _ _
    | true =>
      have hv := hp.eval inp w.val _ (closed w List.mem_cons_self)
      have hm := maskExpr_agree (dstBits l w.dst) w.val (pre'.read inp)
      exact fun i hi => (hv i hi).trans (hm i hi).symm

theorem arrayWrites_correct (l : Live) (inp : Env S.inps) (pre pre' : State S)
    (hp : Related l pre pre') (c : Bool) (ws : List (ArrayWrite S))
    (closed : ∀ w ∈ ws, arrayReads l w ⊆ l) (x y : State S) (h : Related l x y) :
    Related l (arrayWritesIf c pre inp ws x) (arrayWritesIf c pre' inp (ws.map (arrayWrite l)) y) := by
  induction ws generalizing x y with
  | nil => exact h
  | cons w ws ih =>
    apply ih (fun w hw => closed w (List.mem_cons_of_mem _ hw))
    have hw := closed w List.mem_cons_self
    have he := (hp.eval inp w.en _ ((Finset.subset_union_left.trans
      (Finset.subset_union_left.trans Finset.subset_union_left)).trans hw)).full
    have hi := (hp.eval inp w.idx _ ((Finset.subset_union_right.trans
      (Finset.subset_union_left.trans Finset.subset_union_left)).trans hw)).full
    have hd := hp.eval inp w.data _ ((Finset.subset_union_right.trans Finset.subset_union_left).trans hw)
    have hd' : Agree (wanted l 2 w.dst.idx w.shape.2)
        (w.data.eval (pre.read inp)) ((arrayWrite l w).data.eval (pre'.read inp)) :=
      fun i hi => (hd i hi).trans ((maskExpr_agree _ w.data (pre'.read inp)) i hi).symm
    have hm : w.mask.map (fun e => e.eval (pre.read inp)) = w.mask.map (fun e => e.eval (pre'.read inp)) := by
      cases eq : w.mask with
      | none => rfl
      | some m =>
        have sub : allReads m ⊆ l := by
          have := Finset.subset_union_right.trans hw
          simpa only [arrayReads,eq,Option.map,Option.getD] using this
        simp only [Option.map_some, (hp.eval inp m _ sub).full]
    refine ⟨h.regs,h.wires,h.arrs,?_⟩
    change ArrayAgree (arrayFields l) (x.next.set w.dst _) (y.next.set w.dst _)
    apply h.next.set w.dst
    simp only [arrayWrite,he,hi,hm]
    exact fieldMaskedWrite _ _ _ _ _ _ _ _ _ hd' (h.next _ w.dst)

theorem action_correct {l : Live} (a : Action S) (inp : Env S.inps)
    (closed : actionReads l a ⊆ l) (x y : State S) (h : Related l x y) :
    Related l (a.step inp x) ((action l a).step inp y) := by
  have hg := (h.eval inp a.guard _ (action_guard closed)).full
  have fires : (action l a).fires inp y = a.fires inp x := by
    simp only [Action.fires,action,hg]
    rfl
  rw [Action.step_eq_arrayWritesIf, Action.step_eq_arrayWritesIf,fires]
  apply arrayWrites_correct l inp x y h _ a.arrayWrites (action_array closed)
  exact writes_correct l inp x y h _ a.writes (action_write closed) x y h

@[simp] theorem schedule_regFp (l : Live) (s : Sched S) : (schedule l s).regFp = s.regFp := by
  induction s <;> simp_all [schedule,Sched.regFp,action,List.any_map,Function.comp_def]
  funext i
  congr 1
  funext wr
  cases wr with | mk w dst val => cases dst <;> rfl
@[simp] theorem schedule_wireFp (l : Live) (s : Sched S) : (schedule l s).wireFp = s.wireFp := by
  induction s <;> simp_all [schedule,Sched.wireFp,action,List.any_map,Function.comp_def]
  funext i
  congr 1
  funext wr
  cases wr with | mk w dst val => cases dst <;> rfl
@[simp] theorem schedule_arrFp (l : Live) (s : Sched S) : (schedule l s).arrFp = s.arrFp := by
  induction s <;> simp_all [schedule,Sched.arrFp,action,List.any_map,Function.comp_def,arrayWrite]

theorem Related.select {l : Live} {a a' b b' : State S}
    (ha : Related l a a') (hb : Related l b b') (pr pw pa : Nat → Bool) :
    Related l (State.select pr pw pa a b) (State.select pr pw pa a' b') := by
  constructor
  · intro w m
    simp only [State.select,HList.get_select]
    split <;> first | exact ha.regs _ _ | exact hb.regs _ _
  · intro w m
    simp only [State.select,HList.get_select]
    split <;> first | exact ha.wires _ _ | exact hb.wires _ _
  · exact ha.arrs
  · intro shape m
    simp only [State.select,HList.get_select]
    split <;> first | exact ha.next _ _ | exact hb.next _ _

/-- The simulation invariant holds after every schedule, including schedules
with overlapping parallel footprints: this theorem needs no extra WF premise. -/
theorem schedule_correct {l : Live} (s : Sched S) (inp : Env S.inps)
    (closed : requirements l s ⊆ l) (x y : State S) (h : Related l x y) :
    Related l (s.run inp x) ((schedule l s).run inp y) := by
  induction s generalizing x y with
  | skip => exact h
  | rule n a => exact action_correct a inp closed x y h
  | seq a b iha ihb =>
    exact ihb (Finset.subset_union_right.trans closed) _ _
      (iha (Finset.subset_union_left.trans closed) _ _ h)
  | par a b iha ihb =>
    simp only [schedule,Sched.run,schedule_regFp,schedule_wireFp,schedule_arrFp]
    exact (iha (Finset.subset_union_left.trans closed) _ _ h).select
      (ihb (Finset.subset_union_right.trans closed) _ _ h) _ _ _

theorem cycle_correct {l : Live} (d : Design S) (valid : Valid l d)
    (inp : Env S.inps) (r r' : Env S.regs) (a a' : Arrays S.arrs)
    (hr : EnvAgree (wanted l 0) r r') (ha : ArrayAgree (arrayFields l) a a') :
    Related l (d.cycle inp r a) ((apply l d).cycle inp r' a') :=
  schedule_correct d.sched inp valid.2 _ _
    ⟨hr,fun _ _ => Agree.refl _ _,ha,ha⟩

private theorem output_live {l : Live} {d : Design S} (valid : Valid l d)
    (out : Sigma (Mem S.wires)) (member : out ∈ d.outputs) :
    wanted l 1 out.2.idx out.1 = Finset.range out.1 := by
  apply Finset.filter_eq_self.mpr
  intro i hi
  exact valid.1 ((fold_union_member
    (fun o : Sigma (Mem S.wires) => (Finset.range o.1).image (fun b => (1,o.2.idx,b)))
    d.outputs out member ∅) (Finset.mem_image.mpr ⟨i,hi,rfl⟩))

theorem Related.output {l : Live} {d : Design S} (valid : Valid l d)
    {x y : State S} (h : Related l x y) (out : Sigma (Mem S.wires)) (member : out ∈ d.outputs) :
    x.wires.get out.2 = y.wires.get out.2 := by
  have hw := h.wires out.1 out.2
  rw [output_live valid out member] at hw
  exact hw.full

/-- State after `n` complete cycles, starting from the specified register reset
and zero arrays. The next call to `Design.cycle` produces cycle `n`'s outputs. -/
def execution (d : Design S) (inputs : Nat → Env S.inps) : Nat → State S
  | 0 => ⟨d.reset,d.wireInit,Arrays.zero S.arrs,Arrays.zero S.arrs⟩
  | n+1 => let prev := execution d inputs n
           d.cycle (inputs n) prev.regs prev.next

theorem execution_correct {l : Live} (d : Design S) (valid : Valid l d)
    (inputs : Nat → Env S.inps) (n : Nat) :
    Related l (execution d inputs n) (execution (apply l d) inputs n) := by
  induction n with
  | zero => exact Related.refl _ _
  | succ n ih => exact cycle_correct d valid _ _ _ _ _ ih.regs ih.next

/-- Observable behavior of the automatic pass, for every input sequence and
every cycle from reset, stated directly in terms of `Design.cycle`. -/
theorem checked_outputs_equal (l : Live) (d : Design S) (inputs : Nat → Env S.inps) (n : Nat)
    (out : Sigma (Mem S.wires)) (member : out ∈ d.outputs) :
    let p := checked l d
    let original := execution d inputs n
    let pruned := execution p inputs n
    (p.cycle (inputs n) pruned.regs pruned.next).wires.get out.2 =
      (d.cycle (inputs n) original.regs original.next).wires.get out.2 := by
  unfold checked
  dsimp only
  split
  · rename_i valid
    exact ((cycle_correct d valid _ _ _ _ _
      (execution_correct d valid inputs n).regs
      (execution_correct d valid inputs n).next).output valid out member).symm
  · rfl

theorem outputs_equal (d : Design S) (inputs : Nat → Env S.inps) (n : Nat)
    (out : Sigma (Mem S.wires)) (member : out ∈ d.outputs) (fuel : Nat := 256) :
    let p := run d fuel
    let original := execution d inputs n
    let pruned := execution p inputs n
    (p.cycle (inputs n) pruned.regs pruned.next).wires.get out.2 =
      (d.cycle (inputs n) original.regs original.next).wires.get out.2 :=
  checked_outputs_equal _ d inputs n out member

@[simp] theorem run_outputs (d : Design S) (fuel : Nat) : (run d fuel).outputs = d.outputs := by
  unfold run checked; split <;> rfl

end XBlue.Prune
