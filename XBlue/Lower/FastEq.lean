-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import XBlue.Lower.Fast
import XBlue.Lower.Binds
import XBlue.Lower.Layout

/-!
# L5: the direct lowering is the lowering

`lowerFast d n = lower d n`: the two `Body`s are equal. `Fast.sched` follows
`compileSched` step by step, so the proof is a simulation: `Sim vid mid μ ν`
says that the numbering `vid`/`mid` of the netlist signals named by `μ`
agrees with the variable numbers recorded in `ν`; `sched_sim` unrolls
`compileSched` against `Fast.sched`.
-/

namespace XBlue
namespace Lower

open VB (VarId MemId CombItem Stmt)

variable {S : Sig}

/-! ## Expressions -/

theorem toVB_map {V V' : Nat → Type} (g : ∀ w, V w → V' w) (vid mid : ∀ w, V' w → Nat)
    {w : Nat} (e : Expr V w) :
    (e.map g).toVB vid mid = e.toVB (fun w v => vid w (g w v)) (fun w v => mid w (g w v)) := by
  induction e <;> simp_all [Expr.map, Expr.toVB]

/-! ## Lists -/

theorem getD_set_list {α : Type} (l : List α) (i j : Nat) (x z : α) :
    (l.set i x).getD j z = if i = j ∧ i < l.length then x else l.getD j z := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases hi : i < l.length
    · simp [hi]
    · simp [hi]
  · simp [h]

theorem getD_selL {α : Type} (p : Nat → Bool) (a b : List α) (hl : a.length = b.length) (i : Nat)
    (hi : i < a.length) (z : α) :
    (Fast.selL p a b).getD i z = if p i then b.getD i z else a.getD i z := by
  simp only [Fast.selL, List.getD_eq_getElem?_getD]
  have h1 : i < (List.zip a b).zipIdx.length := by simp [hl]; omega
  rw [List.getElem?_map, List.getElem?_eq_getElem h1]
  simp [List.getElem_zipIdx, List.getElem_zip, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hl ▸ hi)]

theorem length_selL {α : Type} (p : Nat → Bool) (a b : List α) (hl : a.length = b.length) :
    (Fast.selL p a b).length = a.length := by
  simp [Fast.selL, hl]

/-! ## The simulation relation -/

/-- A write port by the variables of its signals. -/
def portOf {Γ : List Nat} {sh : ArrayShape} (vid : ∀ w, Mem Γ w → Nat) (p : AW Γ sh) : Fast.Port :=
  ⟨vid _ p.en, vid _ p.idx, vid _ p.data, p.mask.map (vid _)⟩

/-- The variable numbers `ν` and the numbering `vid`/`mid` of the signals named by `μ` agree. -/
structure Sim {Γ : List Nat} (vid mid : ∀ w, Mem Γ w → Nat) (μ : SigMap S Γ) (ν : Fast.NS) : Prop where
  lenR : ν.regs.length = S.regs.length
  lenW : ν.wires.length = S.wires.length
  lenA : ν.arrw.length = S.arrs.length
  regs : ∀ w (m : Mem S.regs w), ν.regs.getD m.idx 0 = vid w (μ.regs.get m)
  wires : ∀ w (m : Mem S.wires w), ν.wires.getD m.idx 0 = vid w (μ.wires.get m)
  inps : ∀ w (m : Mem S.inps w), ν.inps.getD m.idx 0 = vid w (μ.inps.get m)
  midR : ∀ w (m : Mem S.regs w), mid w (μ.regs.get m) = 0
  midW : ∀ w (m : Mem S.wires w), mid w (μ.wires.get m) = 0
  midI : ∀ w (m : Mem S.inps w), mid w (μ.inps.get m) = 0
  vidA : ∀ sh (m : Mem S.arrs sh), vid _ (μ.arrs.get m) = 0
  midA : ∀ sh (m : Mem S.arrs sh), mid _ (μ.arrs.get m) = m.idx
  arrw : ∀ sh (m : Mem S.arrs sh), ν.arrw.getD m.idx [] = (μ.arrw.get m).map (portOf vid)

variable {Γ Γ' : List Nat} {vid mid : ∀ w, Mem Γ w → Nat} {μ : SigMap S Γ} {ν : Fast.NS}

theorem Sim.src (h : Sim vid mid μ ν) : ∀ w (v : Src S w),
    vid w (μ.src w v) = ν.vid w v ∧ mid w (μ.src w v) = Fast.mid w v
  | _, .reg m => ⟨(h.regs _ m).symm, h.midR _ m⟩
  | _, .wire m => ⟨(h.wires _ m).symm, h.midW _ m⟩
  | _, .inp m => ⟨(h.inps _ m).symm, h.midI _ m⟩
  | _, .arr m => ⟨h.vidA _ m, h.midA _ m⟩

theorem Sim.cur (h : Sim vid mid μ ν) {w : Nat} : ∀ d : Dst S w, vid w (μ.cur d) = ν.cur d
  | .reg m => (h.regs _ m).symm
  | .wire m => (h.wires _ m).symm

theorem Sim.toVB (h : Sim vid mid μ ν) {w : Nat} (e : RExpr S w) :
    (e.map μ.src).toVB vid mid = e.toVB ν.vid Fast.mid := by
  rw [toVB_map]
  have h1 : (fun w v => vid w (μ.src w v)) = ν.vid := funext fun w => funext fun v => (h.src w v).1
  have h2 : (fun w v => mid w (μ.src w v)) = Fast.mid := funext fun w => funext fun v => (h.src w v).2
  rw [h1, h2]

theorem Sim.lift (h : Sim vid mid μ ν) (l : Lift Γ Γ') (vid' mid' : ∀ w, Mem Γ' w → Nat)
    (hv : ∀ w (x : Mem Γ w), vid' w (l w x) = vid w x)
    (hm : ∀ w (x : Mem Γ w), mid' w (l w x) = mid w x) : Sim vid' mid' (μ.lift l) ν where
  lenR := h.lenR
  lenW := h.lenW
  lenA := h.lenA
  regs w m := by simp only [SigMap.lift, HList.get_map]; rw [hv]; exact h.regs w m
  wires w m := by simp only [SigMap.lift, HList.get_map]; rw [hv]; exact h.wires w m
  inps w m := by simp only [SigMap.lift, HList.get_map]; rw [hv]; exact h.inps w m
  midR w m := by simp only [SigMap.lift, HList.get_map]; rw [hm]; exact h.midR w m
  midW w m := by simp only [SigMap.lift, HList.get_map]; rw [hm]; exact h.midW w m
  midI w m := by simp only [SigMap.lift, HList.get_map]; rw [hm]; exact h.midI w m
  vidA sh m := by simp only [SigMap.lift, HList.get_map]; rw [hv]; exact h.vidA sh m
  midA sh m := by simp only [SigMap.lift, HList.get_map]; rw [hm]; exact h.midA sh m
  arrw sh m := by
    simp only [SigMap.lift, HList.get_map]
    rw [h.arrw sh m, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp, portOf, AW.lift]
    rw [hv, hv, hv]
    cases p.mask <;> simp [hv]

theorem Sim.write (h : Sim vid mid μ ν) {w : Nat} (d : Dst S w) (x : Mem Γ w) (t : VarId)
    (hx : vid w x = t) (hm : mid w x = 0) : Sim vid mid (μ.write d x) (ν.write d t) := by
  cases d with
  | reg m0 =>
    refine ⟨?_, h.lenW, h.lenA, ?_, h.wires, h.inps, ?_, h.midW, h.midI, h.vidA, h.midA, h.arrw⟩
    · simp [Fast.NS.write, h.lenR]
    · intro w' m'
      simp only [Fast.NS.write, SigMap.write]
      rw [getD_set_list]
      by_cases hi : m0.idx = m'.idx
      · obtain rfl := Mem.width_eq m0 m' hi
        obtain rfl := Mem.eq_of_idx m0 m' hi
        rw [if_pos ⟨hi, by rw [h.lenR]; exact Mem.idx_lt m0⟩, HList.get_set_same, hx]
      · rw [if_neg (fun hh => hi hh.1), HList.get_set_ne _ _ _ _ hi]; exact h.regs w' m'
    · intro w' m'
      simp only [SigMap.write]
      by_cases hi : m0.idx = m'.idx
      · obtain rfl := Mem.width_eq m0 m' hi
        obtain rfl := Mem.eq_of_idx m0 m' hi
        rw [HList.get_set_same]; exact hm
      · rw [HList.get_set_ne _ _ _ _ hi]; exact h.midR w' m'
  | wire m0 =>
    refine ⟨h.lenR, ?_, h.lenA, h.regs, ?_, h.inps, h.midR, ?_, h.midI, h.vidA, h.midA, h.arrw⟩
    · simp [Fast.NS.write, h.lenW]
    · intro w' m'
      simp only [Fast.NS.write, SigMap.write]
      rw [getD_set_list]
      by_cases hi : m0.idx = m'.idx
      · obtain rfl := Mem.width_eq m0 m' hi
        obtain rfl := Mem.eq_of_idx m0 m' hi
        rw [if_pos ⟨hi, by rw [h.lenW]; exact Mem.idx_lt m0⟩, HList.get_set_same, hx]
      · rw [if_neg (fun hh => hi hh.1), HList.get_set_ne _ _ _ _ hi]; exact h.wires w' m'
    · intro w' m'
      simp only [SigMap.write]
      by_cases hi : m0.idx = m'.idx
      · obtain rfl := Mem.width_eq m0 m' hi
        obtain rfl := Mem.eq_of_idx m0 m' hi
        rw [HList.get_set_same]; exact hm
      · rw [HList.get_set_ne _ _ _ _ hi]; exact h.midW w' m'

theorem getD_modify_list {α : Type} (l : List α) (i j : Nat) (f : α → α) (z : α) :
    (l.modify i f).getD j z = if i = j ∧ i < l.length then f (l.getD j z) else l.getD j z := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_modify]
  by_cases h : i = j
  · subst h
    by_cases hi : i < l.length
    · simp [hi, List.getElem?_eq_getElem hi]
    · simp [hi, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
  · simp [h]

theorem Sim.writeArr (h : Sim vid mid μ ν) {sh : ArrayShape} (m0 : Mem S.arrs sh) (x : AW Γ sh)
    (p : Fast.Port) (hp : portOf vid x = p) :
    Sim vid mid (μ.writeArr m0 x) { ν with arrw := ν.arrw.modify m0.idx (· ++ [p]) } := by
  refine ⟨h.lenR, h.lenW, ?_, h.regs, h.wires, h.inps, h.midR, h.midW, h.midI, h.vidA, h.midA, ?_⟩
  · simp [h.lenA]
  · intro sh' m'
    simp only [SigMap.writeArr]
    rw [getD_modify_list]
    by_cases hi : m0.idx = m'.idx
    · obtain rfl := Mem.width_eq m0 m' hi
      obtain rfl := Mem.eq_of_idx m0 m' hi
      rw [if_pos ⟨hi, by rw [h.lenA]; exact Mem.idx_lt m0⟩, HList.get_set_same, h.arrw,
        List.map_append]
      simp [hp]
    · rw [if_neg (fun hh => hi hh.1), HList.get_set_ne _ _ _ _ hi]; exact h.arrw sh' m'

theorem Sim.select {a b : SigMap S Γ} {νa νb : Fast.NS} (pr pw pa : Nat → Bool)
    (ha : Sim vid mid a νa) (hb : Sim vid mid b νb) :
    Sim vid mid (SigMap.select pr pw pa a b)
      ⟨Fast.selL pr νa.regs νb.regs, Fast.selL pw νa.wires νb.wires, νa.inps,
        Fast.selL pa νa.arrw νb.arrw⟩ := by
  have lR : νa.regs.length = νb.regs.length := ha.lenR.trans hb.lenR.symm
  have lW : νa.wires.length = νb.wires.length := ha.lenW.trans hb.lenW.symm
  have lA : νa.arrw.length = νb.arrw.length := ha.lenA.trans hb.lenA.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ha.inps, ?_, ?_, ha.midI, ha.vidA, ha.midA, ?_⟩
  · simp [length_selL _ _ _ lR, ha.lenR]
  · simp [length_selL _ _ _ lW, ha.lenW]
  · simp [length_selL _ _ _ lA, ha.lenA]
  · intro w m
    simp only [SigMap.select, HList.get_select]
    rw [getD_selL _ _ _ lR _ (by rw [ha.lenR]; exact Mem.idx_lt m)]
    split
    · exact hb.regs w m
    · exact ha.regs w m
  · intro w m
    simp only [SigMap.select, HList.get_select]
    rw [getD_selL _ _ _ lW _ (by rw [ha.lenW]; exact Mem.idx_lt m)]
    split
    · exact hb.wires w m
    · exact ha.wires w m
  · intro w m
    simp only [SigMap.select, HList.get_select]
    split
    · exact hb.midR w m
    · exact ha.midR w m
  · intro w m
    simp only [SigMap.select, HList.get_select]
    split
    · exact hb.midW w m
    · exact ha.midW w m
  · intro sh m
    simp only [SigMap.select, HList.get_select]
    rw [getD_selL _ _ _ lA _ (by rw [ha.lenA]; exact Mem.idx_lt m)]
    split
    · exact hb.arrw sh m
    · exact ha.arrw sh m

theorem getD_map_range_list {α : Type} (n : Nat) (f : Nat → α) (i : Nat) (z : α) (hi : i < n) :
    ((List.range n).map f).getD i z = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem baseVar_reg (S : Sig) (j : Nat) (h : j < S.regs.length) : baseVar S j = regId S j := by
  unfold baseVar; rw [if_pos h]

theorem baseVar_inp (S : Sig) (j : Nat) (h : j < S.inps.length) :
    baseVar S (S.regs.length + j) = inpId S j := by
  unfold baseVar
  rw [if_neg (by omega), if_pos (by omega)]
  exact congrArg (inpId S) (by omega)

theorem baseVar_wire (S : Sig) (j : Nat) (h : j < S.wires.length) :
    baseVar S (S.regs.length + (S.inps.length + j)) = initId S j := by
  unfold baseVar
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  exact congrArg (initId S) (by omega)

theorem baseVar_arr (S : Sig) (j : Nat) :
    baseVar S (S.regs.length + (S.inps.length + (S.wires.length + j))) = 0 := by
  unfold baseVar
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem baseMem_small (S : Sig) (p : Nat) (h : p < S.regs.length + S.inps.length + S.wires.length) :
    baseMem S p = 0 := by
  show p - (S.regs.length + S.inps.length + S.wires.length) = 0
  omega

/-- The initial numbering. -/
theorem sim_init (S : Sig) :
    Sim (S := S) (fun _ m => baseVar S m.idx) (fun _ m => baseMem S m.idx) (baseMap S) (Fast.init S) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Fast.init]
  · simp [Fast.init]
  · simp [Fast.init]
  · intro w m
    have hl := Mem.idx_lt m
    simp only [baseMap, HList.get_map, HList.get_mems, Mem.idx_inl, Fast.init]
    rw [getD_map_range_list _ _ _ _ hl, baseVar_reg S _ hl]
  · intro w m
    have hl := Mem.idx_lt m
    simp only [baseMap, HList.get_map, HList.get_mems, Mem.idx_inl, Mem.idx_inr, Fast.init]
    rw [getD_map_range_list _ _ _ _ hl, baseVar_wire S _ hl]
  · intro w m
    have hl := Mem.idx_lt m
    simp only [baseMap, HList.get_map, HList.get_mems, Mem.idx_inl, Mem.idx_inr, Fast.init]
    rw [getD_map_range_list _ _ _ _ hl, baseVar_inp S _ hl]
  · intro w m
    have hl := Mem.idx_lt m
    simp only [baseMap, HList.get_map, HList.get_mems, Mem.idx_inl]
    exact baseMem_small S _ (by omega)
  · intro w m
    have hl := Mem.idx_lt m
    simp only [baseMap, HList.get_map, HList.get_mems, Mem.idx_inl, Mem.idx_inr]
    exact baseMem_small S _ (by omega)
  · intro w m
    have hl := Mem.idx_lt m
    simp only [baseMap, HList.get_map, HList.get_mems, Mem.idx_inl, Mem.idx_inr]
    exact baseMem_small S _ (by omega)
  · intro sh m
    simp only [baseMap, HList.get_map, HList.get_mems, Mem.idx_mapIndex, Mem.idx_inr]
    exact baseVar_arr S _
  · intro sh m
    have hl := Mem.idx_lt m
    simp only [baseMap, HList.get_map, HList.get_mems, Mem.idx_mapIndex, Mem.idx_inr]
    show _ - _ = _
    omega
  · intro sh m
    have hl := Mem.idx_lt m
    simp only [baseMap, HList.get_map, HList.get_mems, Fast.init]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl]
    rfl

/-! ## Unrolling `compileSched` against `Fast.sched` -/

/-- The expression translation `lowerFast` runs the walk with. -/
def trI : ∀ {w}, RExpr S w → Fast.NS → Id (VB.Expr w) := fun e ν => pure (e.toVB ν.vid Fast.mid)

/-- `b` with binds `N` and temporaries `T` emitted before it. -/
def prefixAdd (N : List CombItem) (T : List Nat) (b : Body) : Body :=
  ⟨N ++ b.binds, T ++ b.temps, b.seq, b.outs⟩

theorem prefixAdd_prefixAdd (N N' : List CombItem) (T T' : List Nat) (b : Body) :
    prefixAdd N T (prefixAdd N' T' b) = prefixAdd (N ++ N') (T ++ T') b := by
  simp [prefixAdd]

theorem prefixAdd_nil (b : Body) : prefixAdd [] [] b = b := by simp [prefixAdd]

/-- The result of unrolling a stage: a final context, lift, numbering and signal map. -/
def Unrolled (d : Design S) {Γ : List Nat} (vid mid : ∀ w, Mem Γ w → Nat)
    (bodyIn : Body) (acc : Fast.Acc) (r : Fast.NS × Fast.Acc) (κ : Cont S Γ) : Prop :=
  ∃ (Γ' : List Nat) (l : Lift Γ Γ') (vid' mid' : ∀ w, Mem Γ' w → Nat) (μ' : SigMap S Γ')
    (N : List CombItem) (T : List Nat),
    (∀ w (x : Mem Γ w), vid' w (l w x) = vid w x) ∧ (∀ w (x : Mem Γ w), mid' w (l w x) = mid w x) ∧
    Sim vid' mid' μ' r.1 ∧ r.2.binds = N.reverse ++ acc.binds ∧ r.2.temps = T.reverse ++ acc.temps ∧
    bodyIn = prefixAdd N T (blockBody d vid' mid' r.2.k (κ Γ' l μ'))

theorem writes_sim (d : Design S) :
    ∀ (ws : List (Write S)) {Γ : List Nat} (vid mid : ∀ w, Mem Γ w → Nat) (g : Mem Γ 1)
      (pre acc : SigMap S Γ) (κ : Cont S Γ) (preν ν : Fast.NS) (accF : Fast.Acc) (gv : VarId),
      vid 1 g = gv → Sim vid mid pre preν → Sim vid mid acc ν →
      Unrolled d vid mid (blockBody d vid mid accF.k (compileWrites g pre acc ws κ)) accF
        (Fast.writes trI d preν gv ws ν accF) κ
  | [], _, vid, mid, g, pre, acc, κ, preν, ν, accF, gv, hg, hpre, hacc => by
    subst hg
    refine ⟨_, fun _ m => m, vid, mid, acc, [], [], fun _ _ => rfl, fun _ _ => rfl, hacc, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · simp only [compileWrites, prefixAdd_nil]; rfl
  | wr :: ws, _, vid, mid, g, pre, acc, κ, preν, ν, accF, gv, hg, hpre, hacc => by
    subst hg
    have hexp : ((Expr.mux (.var g) (wr.val.map pre.src) (.var (acc.cur wr.dst)) :
        Expr (Mem _) wr.w).toVB vid mid) =
        VB.Expr.mux (.var (vid 1 g) 1) (wr.val.toVB preν.vid Fast.mid) (.var (ν.cur wr.dst) wr.w) := by
      simp only [Expr.toVB]
      rw [hpre.toVB, hacc.cur]
    have hfw : Fast.writes trI d preν (vid 1 g) (wr :: ws) ν accF =
        Fast.writes trI d preν (vid 1 g) ws (ν.write wr.dst (tempId d accF.k))
          ⟨.assign (.var (tempId d accF.k) 0 wr.w) (VB.Expr.mux (.var (vid 1 g) 1)
            (wr.val.toVB preν.vid Fast.mid) (.var (ν.cur wr.dst) wr.w)) :: accF.binds,
            wr.w :: accF.temps, accF.k + 1⟩ := rfl
    obtain ⟨Γ', l, vid', mid', μ', N, T, hv, hm, hsim, hb, ht, hbody⟩ :=
      writes_sim d ws (consId (tempId d accF.k) vid) (consId 0 mid) (.there g)
        (pre.lift fun _ => .there) ((acc.lift fun _ => .there).write wr.dst .here)
        (fun Γ' l μ => κ Γ' (fun _ x => l _ (.there x)) μ) preν
        (ν.write wr.dst (tempId d accF.k)) ⟨_, _, accF.k + 1⟩ (vid 1 g) rfl
        (hpre.lift (fun _ => Mem.there) _ _ (fun _ _ => rfl) (fun _ _ => rfl))
        ((hacc.lift (fun _ => Mem.there) _ _ (fun _ _ => rfl) (fun _ _ => rfl)).write wr.dst
          Mem.here _ rfl rfl)
    refine ⟨Γ', fun _ x => l _ (.there x), vid', mid', μ',
      .assign (.var (tempId d accF.k) 0 wr.w) (VB.Expr.mux (.var (vid 1 g) 1)
        (wr.val.toVB preν.vid Fast.mid) (.var (ν.cur wr.dst) wr.w)) :: N, wr.w :: T,
      fun w x => hv w _, fun w x => hm w _, hsim, ?_, ?_, ?_⟩
    · refine (congrArg (fun r => r.2.binds) hfw).trans (hb.trans ?_)
      simp <;> rfl
    · refine (congrArg (fun r => r.2.temps) hfw).trans (ht.trans ?_)
      simp <;> rfl
    · simp only [compileWrites, blockBody, hexp]
      rw [hbody]
      rfl

theorem arrayWrites_sim (d : Design S) :
    ∀ (ws : List (ArrayWrite S)) {Γ : List Nat} (vid mid : ∀ w, Mem Γ w → Nat) (g : Mem Γ 1)
      (pre acc : SigMap S Γ) (κ : Cont S Γ) (preν ν : Fast.NS) (accF : Fast.Acc) (gv : VarId),
      vid 1 g = gv → Sim vid mid pre preν → Sim vid mid acc ν →
      Unrolled d vid mid (blockBody d vid mid accF.k (compileArrayWrites g pre acc ws κ)) accF
        (Fast.arrayWrites trI d preν gv ws ν accF) κ
  | [], _, vid, mid, g, pre, acc, κ, preν, ν, accF, gv, hg, hpre, hacc => by
    subst hg
    refine ⟨_, fun _ m => m, vid, mid, acc, [], [], fun _ _ => rfl, fun _ _ => rfl, hacc, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · simp only [compileArrayWrites, prefixAdd_nil]; rfl
  | wr :: ws, Γ, vid, mid, g, pre, acc, κ, preν, ν, accF, gv, hg, hpre, hacc => by
    subst hg
    -- the four temporaries and the numberings after each bind
    let t0 := tempId d accF.k
    let t1 := tempId d (accF.k + 1)
    let t2 := tempId d (accF.k + 1 + 1)
    let t3 := tempId d (accF.k + 1 + 1 + 1)
    let vid1 : ∀ w, Mem (1 :: _) w → Nat := consId (u := 1) t0 vid
    let mid1 : ∀ w, Mem (1 :: _) w → Nat := consId (u := 1) 0 mid
    let vid2 : ∀ w, Mem (wr.shape.1 :: 1 :: _) w → Nat := consId (u := wr.shape.1) t1 vid1
    let mid2 : ∀ w, Mem (wr.shape.1 :: 1 :: _) w → Nat := consId (u := wr.shape.1) 0 mid1
    let vid3 : ∀ w, Mem (wr.shape.2 :: wr.shape.1 :: 1 :: _) w → Nat := consId (u := wr.shape.2) t2 vid2
    let mid3 : ∀ w, Mem (wr.shape.2 :: wr.shape.1 :: 1 :: _) w → Nat := consId (u := wr.shape.2) 0 mid2
    let vid4 : ∀ w, Mem (Memory.maskWidth wr.shape.2 wr.shape.granule :: wr.shape.2 :: wr.shape.1 :: 1 :: _) w → Nat :=
      consId (u := Memory.maskWidth wr.shape.2 wr.shape.granule) t3 vid3
    let mid4 : ∀ w, Mem (Memory.maskWidth wr.shape.2 wr.shape.granule :: wr.shape.2 :: wr.shape.1 :: 1 :: _) w → Nat :=
      consId (u := Memory.maskWidth wr.shape.2 wr.shape.granule) 0 mid3
    have hp1 : Sim vid1 mid1 (pre.lift fun _ => Mem.there) preν :=
      hpre.lift (fun _ => Mem.there) _ _ (fun _ _ => rfl) (fun _ _ => rfl)
    have hp2 : Sim vid2 mid2 (pre.lift fun _ x => Mem.there (Mem.there x)) preν :=
      hpre.lift (fun _ x => Mem.there (Mem.there x)) _ _ (fun _ _ => rfl) (fun _ _ => rfl)
    have hp3 : Sim vid3 mid3 (pre.lift fun _ x => Mem.there (Mem.there (Mem.there x))) preν :=
      hpre.lift (fun _ x => Mem.there (Mem.there (Mem.there x))) _ _ (fun _ _ => rfl) (fun _ _ => rfl)
    have hp4 : Sim vid4 mid4 (pre.lift fun _ x => Mem.there (Mem.there (Mem.there (Mem.there x)))) preν :=
      hpre.lift (fun _ x => Mem.there (Mem.there (Mem.there (Mem.there x)))) _ _
        (fun _ _ => rfl) (fun _ _ => rfl)
    have ha4 : Sim vid4 mid4 (acc.lift fun _ x => Mem.there (Mem.there (Mem.there (Mem.there x)))) ν :=
      hacc.lift (fun _ x => Mem.there (Mem.there (Mem.there (Mem.there x)))) _ _
        (fun _ _ => rfl) (fun _ _ => rfl)
    have e1 : (Expr.mux (.var g) (wr.en.map pre.src) (.const 0) : Expr (Mem _) 1).toVB vid mid =
        VB.Expr.mux (.var (vid 1 g) 1) (wr.en.toVB preν.vid Fast.mid) (.const 0) := by
      simp only [Expr.toVB]
      rw [hpre.toVB]
    have e2 : (wr.idx.map (pre.lift fun _ => Mem.there).src).toVB vid1 mid1 =
        wr.idx.toVB preν.vid Fast.mid := hp1.toVB wr.idx
    have e3 : (wr.data.map (pre.lift fun _ x => Mem.there (Mem.there x)).src).toVB vid2 mid2 =
        wr.data.toVB preν.vid Fast.mid := hp2.toVB wr.data
    have e4 : ((wr.mask.getD (.const 0)).map
        (pre.lift fun _ x => Mem.there (Mem.there (Mem.there x))).src).toVB vid3 mid3 =
        (wr.mask.getD (.const 0)).toVB preν.vid Fast.mid := hp3.toVB _
    let xp : AW (Memory.maskWidth wr.shape.2 wr.shape.granule :: wr.shape.2 :: wr.shape.1 :: 1 :: Γ) wr.shape := ⟨Mem.there (Mem.there (Mem.there Mem.here)), Mem.there (Mem.there Mem.here),
      Mem.there Mem.here, wr.mask.map (fun _ => Mem.here)⟩
    let p : Fast.Port := ⟨t0, t1, t2, wr.mask.map fun _ => t3⟩
    have hpx : portOf vid4 xp = p := by
      simp only [portOf, xp, p]
      cases wr.mask <;> rfl
    let acc4 : Fast.Acc := ⟨
      .assign (.var t3 0 (Memory.maskWidth wr.shape.2 wr.shape.granule))
        ((wr.mask.getD (.const 0)).toVB preν.vid Fast.mid) ::
      .assign (.var t2 0 wr.shape.2) (wr.data.toVB preν.vid Fast.mid) ::
      .assign (.var t1 0 wr.shape.1) (wr.idx.toVB preν.vid Fast.mid) ::
      .assign (.var t0 0 1) (VB.Expr.mux (.var (vid 1 g) 1) (wr.en.toVB preν.vid Fast.mid) (.const 0)) ::
        accF.binds,
      Memory.maskWidth wr.shape.2 wr.shape.granule :: wr.shape.2 :: wr.shape.1 :: 1 :: accF.temps,
      accF.k + 1 + 1 + 1 + 1⟩
    have hfw : Fast.arrayWrites trI d preν (vid 1 g) (wr :: ws) ν accF =
        Fast.arrayWrites trI d preν (vid 1 g) ws
          { ν with arrw := ν.arrw.modify wr.dst.idx (· ++ [p]) } acc4 := rfl
    obtain ⟨Γ', l, vid', mid', μ', N, T, hv, hm, hsim, hb, ht, hbody⟩ :=
      arrayWrites_sim d ws vid4 mid4 (.there (.there (.there (.there g))))
        (pre.lift fun _ x => Mem.there (Mem.there (Mem.there (Mem.there x))))
        ((acc.lift fun _ x => Mem.there (Mem.there (Mem.there (Mem.there x)))).writeArr wr.dst xp)
        (fun Γ' l μ => κ Γ' (fun _ x => l _ (Mem.there (Mem.there (Mem.there (Mem.there x))))) μ)
        preν { ν with arrw := ν.arrw.modify wr.dst.idx (· ++ [p]) } acc4 (vid 1 g) rfl hp4
        (ha4.writeArr wr.dst xp p hpx)
    refine ⟨Γ', fun _ x => l _ (Mem.there (Mem.there (Mem.there (Mem.there x)))), vid', mid', μ',
      [.assign (.var t0 0 1) (VB.Expr.mux (.var (vid 1 g) 1) (wr.en.toVB preν.vid Fast.mid) (.const 0)),
       .assign (.var t1 0 wr.shape.1) (wr.idx.toVB preν.vid Fast.mid),
       .assign (.var t2 0 wr.shape.2) (wr.data.toVB preν.vid Fast.mid),
       .assign (.var t3 0 (Memory.maskWidth wr.shape.2 wr.shape.granule))
        ((wr.mask.getD (.const 0)).toVB preν.vid Fast.mid)] ++ N,
      [1, wr.shape.1, wr.shape.2, Memory.maskWidth wr.shape.2 wr.shape.granule] ++ T,
      fun w x => hv w _, fun w x => hm w _, hsim, ?_, ?_, ?_⟩
    · refine (congrArg (fun r => r.2.binds) hfw).trans (hb.trans ?_)
      simp [acc4]
    · refine (congrArg (fun r => r.2.temps) hfw).trans (ht.trans ?_)
      simp [acc4]
    · simp only [compileArrayWrites, blockBody]
      rw [e1, e2, e3, e4, hbody]
      rfl

theorem action_sim (d : Design S) (a : Action S) {Γ : List Nat} (vid mid : ∀ w, Mem Γ w → Nat)
    (μ : SigMap S Γ) (κ : Cont S Γ) (ν : Fast.NS) (accF : Fast.Acc) (hs : Sim vid mid μ ν) :
    Unrolled d vid mid (blockBody d vid mid accF.k (compileAction a μ κ)) accF
      (Fast.action trI d a ν accF) κ := by
  have e0 : (a.guard.map μ.src).toVB vid mid = a.guard.toVB ν.vid Fast.mid := hs.toVB _
  let t0 := tempId d accF.k
  let acc1 : Fast.Acc := ⟨.assign (.var t0 0 1) (a.guard.toVB ν.vid Fast.mid) :: accF.binds,
    1 :: accF.temps, accF.k + 1⟩
  have hp1 : Sim (consId (u := 1) t0 vid) (consId (u := 1) 0 mid) (μ.lift fun _ => Mem.there) ν :=
    hs.lift (fun _ => Mem.there) _ _ (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨Γ1, l1, vid1, mid1, μ1, N1, T1, hv1, hm1, hsim1, hb1, ht1, hbody1⟩ :=
    writes_sim d a.writes (consId (u := 1) t0 vid) (consId (u := 1) 0 mid) Mem.here
      (μ.lift fun _ => Mem.there) (μ.lift fun _ => Mem.there)
      (fun _ l μ' => compileArrayWrites (l _ .here) ((μ.lift fun _ => .there).lift l) μ' a.arrayWrites
        (fun Γ'' l' μ'' => κ Γ'' (fun _ x => l' _ (l _ (.there x))) μ''))
      ν ν acc1 t0 rfl hp1 hp1
  have hg : vid1 1 (l1 _ Mem.here) = t0 := hv1 1 Mem.here
  obtain ⟨Γ2, l2, vid2, mid2, μ2, N2, T2, hv2, hm2, hsim2, hb2, ht2, hbody2⟩ :=
    arrayWrites_sim d a.arrayWrites vid1 mid1 (l1 _ Mem.here)
      ((μ.lift fun _ => Mem.there).lift l1) μ1
      (fun Γ'' l' μ'' => κ Γ'' (fun _ x => l' _ (l1 _ (.there x))) μ'')
      ν (Fast.writes trI d ν t0 a.writes ν acc1).1 (Fast.writes trI d ν t0 a.writes ν acc1).2 t0 hg
      (hp1.lift l1 vid1 mid1 hv1 hm1) hsim1
  have hfa : Fast.action trI d a ν accF = Fast.arrayWrites trI d ν t0 a.arrayWrites
      (Fast.writes trI d ν t0 a.writes ν acc1).1 (Fast.writes trI d ν t0 a.writes ν acc1).2 := rfl
  refine ⟨Γ2, fun _ x => l2 _ (l1 _ (Mem.there x)), vid2, mid2, μ2,
    .assign (.var t0 0 1) (a.guard.toVB ν.vid Fast.mid) :: (N1 ++ N2), 1 :: (T1 ++ T2),
    fun w x => (hv2 w _).trans ((hv1 w _).trans rfl), fun w x => (hm2 w _).trans ((hm1 w _).trans rfl),
    hsim2, ?_, ?_, ?_⟩
  · refine (congrArg (fun r => r.2.binds) hfa).trans (hb2.trans ?_)
    rw [hb1]
    simp [acc1]
  · refine (congrArg (fun r => r.2.temps) hfa).trans (ht2.trans ?_)
    rw [ht1]
    simp [acc1]
  · simp only [compileAction, blockBody, e0]
    rw [hbody1]
    have h2 : blockBody d vid1 mid1 (Fast.writes trI d ν t0 a.writes ν acc1).2.k
        ((fun _ l μ' => compileArrayWrites (l _ .here) ((μ.lift fun _ => .there).lift l) μ'
          a.arrayWrites (fun Γ'' l' μ'' => κ Γ'' (fun _ x => l' _ (l _ (.there x))) μ'')) Γ1 l1 μ1) =
        _ := hbody2
    rw [h2, hfa]
    simp [prefixAdd, List.append_assoc, t0]

theorem sched_sim (d : Design S) :
    ∀ (sc : Sched S) {Γ : List Nat} (vid mid : ∀ w, Mem Γ w → Nat) (μ : SigMap S Γ)
      (κ : Cont S Γ) (ν : Fast.NS) (accF : Fast.Acc), Sim vid mid μ ν →
      Unrolled d vid mid (blockBody d vid mid accF.k (compileSched sc μ κ)) accF
        (Fast.sched trI d sc ν accF) κ
  | .skip, _, vid, mid, μ, κ, ν, accF, hs => by
    refine ⟨_, fun _ m => m, vid, mid, μ, [], [], fun _ _ => rfl, fun _ _ => rfl, hs, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · simp only [compileSched, prefixAdd_nil]; rfl
  | .rule _ a, _, vid, mid, μ, κ, ν, accF, hs => action_sim d a vid mid μ κ ν accF hs
  | .seq a b, _, vid, mid, μ, κ, ν, accF, hs => by
    obtain ⟨Γa, la, vida, mida, μa, Na, Ta, hva, hma, hsima, hba, hta, hbodya⟩ :=
      sched_sim d a vid mid μ
        (fun _ la μa => compileSched b μa (fun Γb lb μb => κ Γb (fun _ m => lb _ (la _ m)) μb))
        ν accF hs
    obtain ⟨Γb, lb, vidb, midb, μb, Nb, Tb, hvb, hmb, hsimb, hbb, htb, hbodyb⟩ :=
      sched_sim d b vida mida μa (fun Γb lb μb => κ Γb (fun _ m => lb _ (la _ m)) μb)
        (Fast.sched trI d a ν accF).1 (Fast.sched trI d a ν accF).2 hsima
    refine ⟨Γb, fun _ m => lb _ (la _ m), vidb, midb, μb, Na ++ Nb, Ta ++ Tb,
      fun w x => (hvb w _).trans (hva w x), fun w x => (hmb w _).trans (hma w x), hsimb, ?_, ?_, ?_⟩
    · refine hbb.trans ?_
      rw [hba]; simp
    · refine htb.trans ?_
      rw [hta]; simp
    · simp only [compileSched]
      refine hbodya.trans ((congrArg (prefixAdd Na Ta) hbodyb).trans ?_)
      rw [prefixAdd_prefixAdd]
      rfl
  | .par a b, _, vid, mid, μ, κ, ν, accF, hs => by
    obtain ⟨Γa, la, vida, mida, μa, Na, Ta, hva, hma, hsima, hba, hta, hbodya⟩ :=
      sched_sim d a vid mid μ
        (fun _ la μa => compileSched b (μ.lift la) (fun Γb lb μb => κ Γb (fun _ m => lb _ (la _ m))
          (SigMap.select b.regFp b.wireFp b.arrFp (μa.lift lb) μb)))
        ν accF hs
    obtain ⟨Γb, lb, vidb, midb, μb, Nb, Tb, hvb, hmb, hsimb, hbb, htb, hbodyb⟩ :=
      sched_sim d b vida mida (μ.lift la)
        (fun Γb lb μb => κ Γb (fun _ m => lb _ (la _ m))
          (SigMap.select b.regFp b.wireFp b.arrFp (μa.lift lb) μb))
        ν (Fast.sched trI d a ν accF).2 (hs.lift la vida mida hva hma)
    have hsel := Sim.select b.regFp b.wireFp b.arrFp (hsima.lift lb vidb midb hvb hmb) hsimb
    refine ⟨Γb, fun _ m => lb _ (la _ m), vidb, midb,
      SigMap.select b.regFp b.wireFp b.arrFp (μa.lift lb) μb, Na ++ Nb, Ta ++ Tb,
      fun w x => (hvb w _).trans (hva w x), fun w x => (hmb w _).trans (hma w x), ?_, ?_, ?_, ?_⟩
    · exact hsel
    · refine hbb.trans ?_
      rw [hba]; simp
    · refine htb.trans ?_
      rw [hta]; simp
    · simp only [compileSched]
      refine hbodya.trans ((congrArg (prefixAdd Na Ta) hbodyb).trans ?_)
      rw [prefixAdd_prefixAdd]
      rfl

theorem finalStmts_fast (d : Design S) {Γ : List Nat} {vid mid : ∀ w, Mem Γ w → Nat}
    {μ : SigMap S Γ} {ν : Fast.NS} (h : Sim vid mid μ ν) :
    Fast.finalStmts d ν = finalStmts d vid μ.regs μ.arrw := by
  unfold Fast.finalStmts finalStmts
  congr 1
  · refine List.map_congr_left fun e _ => ?_
    obtain ⟨w, m⟩ := e
    simp only []
    rw [h.regs w m]
  · refine List.flatMap_congr fun e _ => ?_
    obtain ⟨sh, m⟩ := e
    simp only []
    rw [h.arrw sh m, List.map_map]
    rfl

theorem outputItems_fast (d : Design S) {Γ : List Nat} {vid mid : ∀ w, Mem Γ w → Nat}
    {μ : SigMap S Γ} {ν : Fast.NS} (h : Sim vid mid μ ν) :
    Fast.outputItems d ν = outputItems d vid μ.wires := by
  unfold Fast.outputItems outputItems
  refine List.map_congr_left fun e _ => ?_
  obtain ⟨⟨w, m⟩, j⟩ := e
  simp only []
  rw [h.wires w m]

/-- **L5.** The direct lowering is the lowering. -/
theorem lowerFast_eq {S : Sig} (d : Design S) (moduleName : String) :
    lowerFast d moduleName = lower d moduleName := by
  obtain ⟨Γ', l, vid', mid', μ', N, T, hv, hm, hsim, hb, ht, hbody⟩ :=
    sched_sim d d.sched (fun _ m => baseVar S m.idx) (fun _ m => baseMem S m.idx) (baseMap S)
      (fun _ _ μ => .ret μ.regs μ.wires μ.arrs μ.arrw) (Fast.init S) ⟨[], [], 0⟩ (sim_init S)
  have hbody' : body d = ⟨N, T, finalStmts d vid' μ'.regs μ'.arrw, outputItems d vid' μ'.wires⟩ := by
    refine hbody.trans ?_
    simp [prefixAdd, blockBody]
  show assemble d moduleName _ = assemble d moduleName (body d)
  rw [hbody']
  congr 1
  show Fast.body d (Fast.sched trI d d.sched (Fast.init S) ⟨[], [], 0⟩) = _
  simp only [Fast.body]
  rw [hb, ht, finalStmts_fast d hsim, outputItems_fast d hsim]
  simp

end Lower
end XBlue
