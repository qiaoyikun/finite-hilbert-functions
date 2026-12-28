import FiniteHilbert.PartitionProduct
import FiniteHilbert.AddPartitions
import FiniteHilbert.TwoRootEquality

/-! All comparisons on a two-point support have one of two orientations. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}
variable {rows other : List (Blocks ℂ)}
open Deformation
variable {S T : NonColumn n}
open scoped PartitionOrder

theorem partTail_zero (P : Nat.Partition m) : partTail P 0 = m := by
  rw [partTail,List.drop_zero,descending_sum]

theorem cross_equal (h : partTail P ≤ partTail Q') (k : partTail Q ≤ partTail P') : m = r := by
  have h₁ := h 0
  have h₂ := k 0
  rw [partTail_zero,partTail_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

theorem duo_routes (hm : 0 < m) (hr : 0 < r) (hs : m+r = n)
    (h : duoNode hm hr hs P' Q' ≤ duoNode hm hr hs P Q) :
    (P' ≤ P ∧ Q' ≤ Q) ∨ (partTail P ≤ partTail Q' ∧ partTail Q ≤ partTail P') := by
  obtain ⟨f,_,he,hp,_⟩ := aligned_profiles (duo_rep hm hr hs P Q) (duo_rep hm hr hs P' Q') h
    (by rw [duo_roots hm hr,duo_roots hm hr])
  rw [duo_roots hm hr,duo_roots hm hr,Finset.image_insert,Finset.image_singleton] at he
  rw [duo_roots hm hr] at hp
  have h₁ := hp 0 (by simp)
  have h₂ := hp 1 (by simp)
  rw [duo_first] at h₁
  rw [duo_second] at h₂
  rcases pair_zero_one he with ⟨e,g⟩|⟨e,g⟩
  · rw [e,duo_first] at h₁
    rw [g,duo_second] at h₂
    exact .inl ⟨(partition_profile ..).mpr h₁,(partition_profile ..).mpr h₂⟩
  rw [e,duo_second] at h₁
  rw [g,duo_first] at h₂
  exact .inr ⟨(partProfile_iff ..).mp h₁,(partProfile_iff ..).mp h₂⟩

theorem duo_swap (hm : 0 < m) (hs : m+m = n) (P Q : Nat.Partition m) :
    duoNode hm hm hs P Q = duoNode hm hm hs Q P :=
  (duo_eq_iff hm hm hs).mpr (.inr ⟨rfl,rfl⟩)

end FiniteHilbert.Segre.Collision
