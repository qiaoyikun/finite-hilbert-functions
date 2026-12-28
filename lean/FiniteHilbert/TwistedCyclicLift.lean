import FiniteHilbert.TwistedPencilRoots
import FiniteHilbert.FullDeterminantInsertion

/-! The least binary value and the cyclic lift commute with field automorphisms. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
open Parameters
variable {D : BinaryForms.Diagram H n} (σ : ℂ ≃+* ℂ)
variable (hD : BinaryForms.Marked.Equivariant D) (hn : 2 ≤ n)

theorem twisted_regular_iff (x : Classes [1,n,2]) :
    twistOrder σ _ x ∉ SingularPencil.locus n ↔ x ∉ SingularPencil.locus n := by
  refine ⟨fun h ↦ ?_,twisted_regular σ⟩
  have hh := twisted_regular σ.symm h
  change (twistOrder σ _).symm (twistOrder σ _ x) ∉ SingularPencil.locus n at hh
  rwa [OrderIso.symm_apply_apply] at hh

include hD

theorem twisted_value (x : Classes [1,n,2]) :
    leastValue D hn (twistOrder σ _ x) = twistOrder σ _ (leastValue D hn x) := by
  by_cases h : x ∉ SingularPencil.locus n
  · exact (at_regular D hn ⟨_,twisted_regular σ h⟩).trans
      ((twisted_map σ hD hn ⟨x,h⟩).trans
        (congrArg (twistOrder σ H) (at_regular D hn ⟨x,h⟩).symm))
  have hs : twistOrder σ _ x ∈ SingularPencil.locus n :=
    not_not.mp (fun he ↦ h ((twisted_regular_iff σ x).mp he))
  rw [leastValue,leastValue,dif_pos hs,dif_pos (not_not.mp h),BinaryForms.Diagram.one,hD]
  exact congrArg D.map (by funext i; simp [BinaryForms.pure])

theorem twisted_lift (v : Classes H) :
    twistOrder σ _ (liftClass D hn v) = liftClass D hn (twistOrder σ _ v) := by
  apply le_antisymm
  · apply (leastValue_le D hn).mp
    rw [twisted_value σ hD,value_lift]
  apply (twistOrder σ _).symm.le_iff_le.mp
  rw [OrderIso.symm_apply_apply]
  apply (leastValue_le D hn).mp
  change leastValue D hn (twistOrder σ.symm _ _) ≤ v
  rw [twisted_value σ.symm hD,value_lift]
  exact ((twistOrder σ H).symm_apply_apply v).le

end FiniteHilbert.Segre.Determinants
