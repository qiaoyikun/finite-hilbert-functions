import FiniteHilbert.QuadraticProfile
import FiniteHilbert.ClosedDimensions
import FiniteHilbert.SummaryCorrect

/-! The full distribution of dimensions on closed classes, for arbitrary H. -/

open HilbertModality Finset
namespace FiniteHilbert.Calculator
open Monomial Monomial.Enumerate Multiplicity

def basicProfile (H : HF) : Counts ℕ :=
  match row? H with
  | some r => Multiplicity.add ∅ (r.dimension r.smallest) 1
  | none => tally (fun D ↦ (obstructions D).card) (orderedSets H)

def profileMap (H : HF) : Counts ℕ :=
  match H with
  | [1,n,q] => if wellFormed H then Quadratic.profile n q else ∅
  | _ => basicProfile H

def closedProfile (H : HF) : List (ℕ × ℕ) := entries (profileMap H)

variable (H : HF)

theorem basic_mass [Fintype (Closed H)] (f : ℕ → ℕ) :
    mass (basicProfile H) f = ∑ a : Closed H, f (Presentation.fiberDimension a.val) := by
  unfold basicProfile
  split
  · rename_i r _
    letI : Subsingleton (Closed H) := (Nat.card_eq_one_iff_unique.mp r.closed).1
    let x : Closed H := ⟨r.smallestClass,(r.closed_iff _).mpr rfl⟩
    rw [add_mass,Multiplicity.empty,zero_add,one_mul,Fintype.sum_subsingleton _ x]
    exact congrArg f (congrArg Dimensions.presentation (r.dimensions r.smallest))
  rw [mass_tally]
  have hn : (orderedSets H).Nodup := List.Nodup.of_map standardWords (by
    rw [orderedSets_map]
    exact (closedList_correct H).1)
  have he : (orderedSets H).toFinset = diagrams H := by ext; simp [mem_orderedSets]
  rw [← List.sum_toFinset _ hn,he,← sum_coe_sort]
  exact Fintype.sum_equiv (classify H) _ _ (fun x ↦ congrArg f (classify_dim x).symm)

theorem profile_mass [Fintype (Closed H)] (f : ℕ → ℕ) :
    mass (profileMap H) f = ∑ a : Closed H, f (Presentation.fiberDimension a.val) := by
  unfold profileMap
  split
  · rename_i n q inst
    split
    · rename_i hw
      rw [Quadratic.profile_spec,Quadratic.distribution,← sum_filter]
      rw [sum_subtype (univ.filter (fun v : Quadratic.Bits n ↦ Quadratic.weight v = q))
        (p := fun v : Quadratic.Bits n ↦ Quadratic.weight v = q)
        (by intro v; simp)]
      apply Fintype.sum_equiv (Quadratic.layers hw)
      intro v
      rw [Quadratic.layer_dimension]
      simp [Quadratic.padded,Quadratic.dim]
    rename_i h
    rw [Multiplicity.empty]
    symm
    apply sum_eq_zero
    intro a _
    exact (h (rep a.val).property.1).elim
  exact basic_mass H f

theorem profile_value (p : ℕ) :
    (profileMap H).getD p 0 =
      Nat.card {a : Closed H // Presentation.fiberDimension a.val = p} := by
  letI : Fintype (Closed H) := Fintype.ofEquiv _ (classify H)
  rw [← value,profile_mass,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter]

theorem closedProfile_correct :
    (closedProfile H).Pairwise (fun a b ↦ a.1 < b.1) ∧
    ∀ p k, (p,k) ∈ closedProfile H ↔ 0 < k ∧
      k = Nat.card {a : Closed H // Presentation.fiberDimension a.val = p} := by
  refine ⟨entries_sorted _,fun p k ↦ ?_⟩
  rw [closedProfile,mem_entries,profile_value]

theorem closedProfile_total :
    ((closedProfile H).map Prod.snd).sum = closedCount H := by
  letI : Fintype (Closed H) := Fintype.ofEquiv _ (classify H)
  rw [closedProfile,sum_entries,profile_mass,closedCount_correct,Nat.card_eq_fintype_card]
  simp

end FiniteHilbert.Calculator
