import FiniteHilbert.QuadraticReflect

/-! Executable counts by dimension on every quadratic layer. -/

open Finset
namespace FiniteHilbert.Monomial.Quadratic
open Multiplicity

def finish (n q a : ℕ) (s : State) : Option ℕ :=
  if s.size = q then some (s.dim + a * (n - s.zeros)) else none

def profile (n q : ℕ) : Counts ℕ :=
  if total n < q then ∅ else
    let k := min q (total n-q)
    let m := min n k
    collect (states k m) (finish m k (n-k)) ∅

theorem finish_spec (n q a : ℕ) (f : ℕ → ℕ) :
    mass (collect (states q n) (finish n q a) ∅) f = distribution n q a f := by
  rw [collect_mass,Multiplicity.empty,zero_add,states_spec,distribution]
  apply sum_congr rfl
  intro v _
  by_cases h : weight v = q
  · rw [if_pos h.le,if_pos h]
    simp [finish,state,h,padded]
  simp [finish,state,h]

theorem profile_spec (n q : ℕ) (f : ℕ → ℕ) :
    mass (profile n q) f = distribution n q 0 f := by
  unfold profile
  split
  · rename_i h
    rw [Multiplicity.empty,beyond f h]
  rename_i h
  exact (finish_spec _ _ _ f).trans (reduce_dimension f (le_of_not_gt h)).symm

theorem profile_correct {n q : ℕ} (hn : 0 < n) (hq : 0 < q) (p : ℕ) :
    (profile n q).getD p 0 = Nat.card (ClosedAt n q p) := by
  rw [← value,profile_spec,distribution,count_dimension hn hq,card_filter]
  apply sum_congr rfl
  intro v _
  by_cases h : weight v = q <;> simp [padded,dim,h]

theorem profile_total (n q : ℕ) :
    mass (profile n q) (fun _ ↦ 1) = count n q := by
  rw [profile_spec,distribution,count_correct,← Nat.card_congr
    ((shapes n).subtypeEquiv (p := fun v ↦ weight v = q)
      (q := fun A ↦ A.val.card = q) (fun v ↦ (congrArg (· = q) (weight_eq v).symm).to_iff)),
    Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter]

end FiniteHilbert.Monomial.Quadratic
