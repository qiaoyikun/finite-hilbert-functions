import FiniteHilbert.FixedInputOrbit

/-! Postcompose the entire input orbit by an arbitrary linear map on the outputs. -/
noncomputable section
open HilbertModality Module LinearMap Filter
namespace FiniteHilbert.SymSq.Fixed

variable {n q k : ℕ} {A B C : Projection n q}

variable {m : ℕ}

theorem Limit.post (h : Limit A B) (w : Vec q →ₗ[ℂ] Vec m) :
    Limit (pull A LinearMap.id w) (pull B LinearMap.id w) := by
  unfold Limit
  rw [← restrict_eq]
  refine map_closure _ (restrict_poly _ _) ?_ h
  rintro _ ⟨f,rfl⟩
  refine ⟨f,?_⟩
  simp only [restrict_eq,pull_comp,LinearMap.id_comp,LinearMap.comp_id]

theorem cancel_output (A : Projection n q) (w : Vec q ≃ₗ[ℂ] Vec m) :
    pull (pull A LinearMap.id w.toLinearMap) LinearMap.id w.symm.toLinearMap = A := by
  rw [pull_comp,LinearMap.comp_id,LinearEquiv.symm_comp,pull_id]

theorem change_iff (w : Vec q ≃ₗ[ℂ] Vec m) :
    Limit (pull A LinearMap.id w.toLinearMap) (pull B LinearMap.id w.toLinearMap) ↔
      Limit A B := by
  refine ⟨fun h ↦ ?_,fun h ↦ h.post _⟩
  simpa only [cancel_output] using h.post w.symm.toLinearMap

end FiniteHilbert.SymSq.Fixed
