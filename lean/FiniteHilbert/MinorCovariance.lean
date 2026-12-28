import FiniteHilbert.MinorForms

/-! Independent row and column operations preserve the systems of minors. -/
noncomputable section
open HilbertModality Module Matrix
namespace FiniteHilbert.SymSq.Minors

variable {n q k : ℕ}

variable {A B : Projection n q}

def change (w : Vec q ≃ₗ[ℂ] Vec q) : Forms q ≃ₗ[ℂ] Forms q where
  toFun F := F ∘ w.dualMap
  invFun F := F ∘ w.dualMap.symm
  left_inv F := funext fun z ↦ congrArg F (w.dualMap.apply_symm_apply z)
  right_inv F := funext fun z ↦ congrArg F (w.dualMap.symm_apply_apply z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem change_apply (w : Vec q ≃ₗ[ℂ] Vec q) (F : Forms q) (z : Dual ℂ (Vec q)) :
    change w F z = F (z.comp w.toLinearMap) := rfl

theorem change_minor {w : Vec q ≃ₗ[ℂ] Vec q} {u v : Vec n ≃ₗ[ℂ] Vec n}
    (h : ∀ x y, w (tensor A x y) = tensor B (u x) (v y))
    (X Y : Fin k → Vec n) :
    change w (minor A X Y) = minor B (u ∘ X) (v ∘ Y) := by
  funext z
  simp only [change_apply,minor,LinearMap.comp_apply,LinearEquiv.coe_coe,h,Function.comp_apply]

theorem covariance (h : TensorEquiv A B) :
    ∃ w : Vec q ≃ₗ[ℂ] Vec q, ∀ k, (system A k).map (change w).toLinearMap = system B k := by
  obtain ⟨w,u,v,he⟩ := h
  refine ⟨w,fun k ↦ ?_⟩
  unfold system
  rw [LinearMap.map_span]
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨⟨X,Y⟩,rfl⟩,rfl⟩
    exact ⟨(u ∘ X,v ∘ Y),(change_minor he X Y).symm⟩
  rintro _ ⟨⟨X,Y⟩,rfl⟩
  refine ⟨_,⟨(u.symm ∘ X,v.symm ∘ Y),rfl⟩,?_⟩
  change change w (minor A (u.symm ∘ X) (v.symm ∘ Y)) = minor B X Y
  rw [change_minor he]
  simp [Function.comp_def]

def width (A : Projection n q) (k : ℕ) := finrank ℂ (system A k)

theorem width_eq (h : TensorEquiv A B) (k : ℕ) : width A k = width B k := by
  obtain ⟨w,hw⟩ := covariance h
  unfold width
  rw [← hw k]
  exact ((change w).submoduleMap (system A k)).finrank_eq

end FiniteHilbert.SymSq.Minors
