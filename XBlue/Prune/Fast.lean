import XBlue.Prune.Expr
import Mathlib.Data.Finset.Sort
import Std.Data.HashSet.Lemmas
namespace XBlue.Prune

private def keyLE (a b : Key) : Prop :=
  a.1 < b.1 ∨ a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ a.2.1 = b.2.1 ∧ a.2.2 ≤ b.2.2)

private instance : DecidableRel keyLE := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
private instance : IsTrans Key keyLE where
  trans := by intros; dsimp [keyLE] at *; omega
private instance : Std.Total keyLE where
  total := by intros; dsimp [keyLE]; omega
private instance : Std.Antisymm keyLE where
  antisymm := by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h h'
    simp only [keyLE] at h h'
    simp only [Prod.mk.injEq]
    omega

/-- A fast union with the ordinary finite-set meaning. Sorting provides a
computable representative of the quotient; hashing then avoids quadratic
membership searches in large cones. -/
def joinFast (a b : Finset Key) : Finset Key :=
  let set := Std.HashSet.ofList (a.sort keyLE ++ b.sort keyLE)
  ⟨set.toList,by
    have distinct := set.distinct_toList
    exact distinct.imp (fun h => beq_eq_false_iff_ne.mp h)⟩

def join (a b : Finset Key) : Finset Key := a ∪ b

@[csimp] theorem join_fast : @join = @joinFast := by
  funext a b
  apply Finset.ext
  intro k
  simp [join,joinFast,Std.HashSet.mem_toList,Std.HashSet.mem_ofList,Finset.mem_sort]

end XBlue.Prune
