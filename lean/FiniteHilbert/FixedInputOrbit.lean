import FiniteHilbert.QuadraticRestriction

/-! Keep output coordinates fixed and take the ordinary Zariski closure of the input orbit. -/
noncomputable section
open HilbertModality Module LinearMap Filter
namespace FiniteHilbert.SymSq.Fixed

variable {n q k : ℕ} {A B C : Projection n q}

def inputOrbit (A : Projection n q) : Set (Law (n+q)) :=
  Set.range fun f : Vec n ≃ₗ[ℂ] Vec n ↦ law (pull A f.toLinearMap LinearMap.id)

def Limit (A B : Projection n q) : Prop := law B ∈ lawClosure (inputOrbit A)

theorem mem (A : Projection n q) : law A ∈ inputOrbit A :=
  ⟨LinearEquiv.refl ℂ _,congrArg law (pull_id A)⟩

theorem of_congruent (f : Vec n ≃ₗ[ℂ] Vec n)
    (h : ∀ x y, tensor B x y = tensor A (f x) (f y)) : law B ∈ inputOrbit A := by
  refine ⟨f,congrArg law (hom_ext fun x y ↦ ?_)⟩
  rw [← tensor_apply,← tensor_apply,tensor_pull]
  exact (h x y).symm

theorem invariant (A : Projection n q) (f : Vec n ≃ₗ[ℂ] Vec n) :
    Set.MapsTo (restrictLaw f.toLinearMap (LinearMap.id : End ℂ (Vec q)))
      (inputOrbit A) (inputOrbit A) := by
  rintro _ ⟨g,rfl⟩
  rw [restrict_eq,pull_comp]
  exact ⟨f.trans g,rfl⟩

theorem Limit.orbit (h : Limit A B) : inputOrbit B ⊆ lawClosure (inputOrbit A) := by
  rintro _ ⟨f,rfl⟩
  change law (pull B f.toLinearMap LinearMap.id) ∈ _
  rw [← restrict_eq]
  exact map_closure _ (restrict_poly _ _) (invariant A f) h

theorem Limit.refl (A : Projection n q) : Limit A A := subset_lawClosure _ (mem A)

theorem Limit.trans (h : Limit A B) (g : Limit B C) : Limit A C := by
  have he : lawClosure (inputOrbit B) ⊆ lawClosure (inputOrbit A) :=
    subset_lawClosure_iff.mpr (by rw [equations_closure]; exact subset_lawClosure_iff.mp h.orbit)
  exact he g

end FiniteHilbert.SymSq.Fixed
