import FiniteHilbert.PencilChains

/-! Checking the ratio on prescribed vectors without taking its inverse. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Four

open scoped Classical

variable {A : Projection 4 2} {L M : Blocks ℂ} {x : Classes [1,4,2]}
variable {J : Vec 4 → Vec 4}

def Fits (A : Projection 4 2) (L : Blocks ℂ) :=
  ∃ h : Regular (tensor A) first, Records (op h) L

theorem Fits.orbit (h : Fits A L) (hx : Represents M x) (hm : Match L M) :
    law A ∈ FiniteHilbert.orbit x := by
  obtain ⟨k,hL⟩ := h
  obtain ⟨B,j,hb,hM⟩ := hx
  obtain ⟨w,g,hw⟩ := (RegularPencil.classification k j (tensor_symm A) (tensor_symm B)).mpr
    ((hL.projective_iff hM).mpr hm)
  have he : A = pull B g.toLinearMap w.symm.toLinearMap := by
    apply SymSq.hom_ext
    intro u v
    rw [← tensor_apply,← tensor_apply,tensor_pull]
    simp only [LinearEquiv.coe_coe,← hw u v,LinearEquiv.symm_apply_apply]
  rw [he]
  exact lawOrbit_trans hb (pull_invertible B g.bijective w.symm.bijective)

theorem Template.fits (hj : Template L J) (h : Regular (tensor A) first)
    (hg : ∀ v w, tensor A (J v) w 0 = tensor A v w 1) : Fits A L := by
  refine ⟨h,hj _ fun v ↦ h.ext fun w ↦ ?_⟩
  rw [op,ratio_spec]
  exact (hg v w).symm

theorem Template.frame (hj : Template L J) (h : Regular (tensor A) first)
    (g : Vec 4 ≃ₗ[ℂ] Vec 4)
    (hg : ∀ v w, tensor A (g (J v)) w 0 = tensor A (g v) w 1) :
    Fits A L := by
  have hh : ∀ v, g.symm.conj (op h) v = J v := by
    intro v
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_symm,LinearEquiv.symm_apply_eq]
    apply h.ext
    intro w
    rw [op,ratio_spec]
    exact (hg v w).symm
  refine ⟨h,(hj _ hh).transfer ⟨g,fun v ↦ ?_⟩⟩
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_symm,LinearEquiv.apply_symm_apply]

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

open Matrix in
theorem Template.matrix (hj : Template L J) (h : Regular (tensor A) first)
    (E : Mat) (hd : E.det ≠ 0)
    (hg : ∀ v w, tensor A (E *ᵥ J v) w 0 = tensor A (E *ᵥ v) w 1) :
    Fits A L := by
  have hi : Function.Injective E.mulVecLin :=
    mulVec_injective_iff_isUnit.mpr ((E.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hd))
  exact hj.frame h (LinearEquiv.ofBijective E.mulVecLin
    ⟨hi,(injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩) hg

end FiniteHilbert.Segre.Four
