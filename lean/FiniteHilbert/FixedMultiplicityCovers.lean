import FiniteHilbert.PartitionOrder
import FiniteHilbert.OrderedCoverDescent

/-! Reflect covers using a parametrization of all records with the same totals. -/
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

structure FixedTotals {A : Type*} [PartialOrder A] (n : ℕ) (g : A → Blocks ℂ) : Prop where
  pos : ∀ p, valid (g p)
  dim : ∀ p, size (g p) = n
  compare : ∀ p q, Dominates (g p) (g q) ↔ q ≤ p
  full : ∀ p L, valid L → total L = total (g p) → ∃ q, L.Perm (g q)

variable {A : Type*} [PartialOrder A] {g : A → Blocks ℂ} {p q : A}

theorem FixedTotals.profile_cover (hg : FixedTotals n g) :
    ProfileCover (g p) (g q) ↔ q ⋖ p := by
  rw [ProfileCover,covBy_iff_lt_and_eq_or_eq,lt_iff_le_not_ge,hg.compare,hg.compare]
  constructor
  · rintro ⟨h,hn,hm⟩
    refine ⟨⟨h,hn⟩,fun k h₁ h₂ ↦ ?_⟩
    rcases hm (g k) (hg.pos k) ((hg.dim k).trans (hg.dim p).symm)
        ((hg.compare p k).mpr h₂) ((hg.compare k q).mpr h₁) with ht|ht
    · exact .inr (le_antisymm h₂ ((hg.compare k p).mp ht))
    exact .inl (le_antisymm ((hg.compare q k).mp ht) h₁)
  rintro ⟨⟨h,hn⟩,hm⟩
  refine ⟨h,hn,fun L hv hs h₁ h₂ ↦ ?_⟩
  obtain ⟨k,he⟩ := hg.full p L hv (funext fun t ↦ (h₁.totals (hg.pos p) hs.symm t).symm)
  have hp : profile L = profile (g k) := funext (perm_profile he)
  unfold Dominates at h₁ h₂ ⊢
  rw [hp] at h₁ h₂ ⊢
  rcases hm k ((hg.compare k q).mp h₂) ((hg.compare p k).mp h₁) with rfl|rfl
  · exact .inr fun _ _ ↦ le_rfl
  exact .inl fun _ _ ↦ le_rfl

theorem FixedTotals.cover (hg : FixedTotals n g)
    (hx : Represents (g p) x) (hy : Represents (g q) y) (h : q ≤ p) :
    y ⋖ x ↔ q ⋖ p :=
  (fixed_iff hx hy ((hg.compare p q).mpr h)).trans hg.profile_cover

end FiniteHilbert.Segre.Collision
