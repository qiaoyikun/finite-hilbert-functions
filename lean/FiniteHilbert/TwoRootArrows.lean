import FiniteHilbert.TwoRootLayer

/-! On unordered pairs take the images of product covers in either orientation. -/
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

theorem product_arrow (hm : 0 < m) (hr : 0 < r) (hs : m+r = n)
    (h : (P',Q') ⋖ (P,Q)) : duoNode hm hr hs P' Q' ⋖ duoNode hm hr hs P Q :=
  (product_cover hm hr hs h.le.1 h.le.2).mpr (Prod.covBy_iff.mp h)

theorem ordered_arrow (hm : 0 < m) (hr : 0 < r) (hs : m+r = n) (hne : m ≠ r) :
    duoNode hm hr hs P' Q' ⋖ duoNode hm hr hs P Q ↔ (P',Q') ⋖ (P,Q) := by
  refine ⟨fun h ↦ ?_,product_arrow hm hr hs⟩
  obtain ⟨h₁,h₂⟩ := (ordered_le hm hr hs hne).mp h.le
  exact Prod.covBy_iff.mpr ((product_cover hm hr hs h₁ h₂).mp h)

theorem unordered_arrow (hm : 0 < m) (hs : m+m = n) (P Q P' Q' : Nat.Partition m) :
    duoNode hm hm hs P' Q' ⋖ duoNode hm hm hs P Q ↔
      (P',Q') ⋖ (P,Q) ∨ (Q',P') ⋖ (P,Q) := by
  constructor
  · intro h
    rcases (unordered_le hm hs _ _ _ _).mp h.le with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact .inl (Prod.covBy_iff.mpr ((product_cover hm hm hs h₁ h₂).mp h))
    rw [duo_swap hm hs P' Q'] at h
    exact .inr (Prod.covBy_iff.mpr ((product_cover hm hm hs h₁ h₂).mp h))
  rintro (h|h)
  · exact product_arrow hm hm hs h
  rw [duo_swap hm hs P' Q']
  exact product_arrow hm hm hs h

end FiniteHilbert.Segre.Collision
