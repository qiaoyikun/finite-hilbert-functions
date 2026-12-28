import FiniteHilbert.QuadraticRestriction

/-! Transitivity by pulling a law-closure test back along fixed linear maps. -/
noncomputable section
open HilbertModality HilbertModality.Quad Module
namespace FiniteHilbert.SymSq

variable {n q m p r s : ℕ} {A : Projection n q} {B : Projection m p} {C : Projection r s}

def changes (A : Projection n q) (m p : ℕ) : Set (Law (m+p)) :=
  {z | ∃ (f : Vec m →ₗ[ℂ] Vec n) (g : Vec q →ₗ[ℂ] Vec p), z = law (pull A f g)}

def Restricts (A : Projection n q) (B : Projection m p) : Prop :=
  law B ∈ lawClosure (changes A m p)

theorem Restricts.of_pull (A : Projection n q) (f : Vec m →ₗ[ℂ] Vec n)
    (g : Vec q →ₗ[ℂ] Vec p) : Restricts A (pull A f g) :=
  subset_lawClosure _ ⟨f,g,rfl⟩

theorem Restricts.refl (A : Projection n q) : Restricts A A := by
  simpa only [pull_id] using Restricts.of_pull A LinearMap.id LinearMap.id

theorem Restricts.pull_right (h : Restricts A B)
    (u : Vec r →ₗ[ℂ] Vec m) (v : Vec p →ₗ[ℂ] Vec s) : Restricts A (pull B u v) := by
  unfold Restricts
  rw [← restrict_eq]
  apply map_closure _ (restrict_poly u v) _ h
  rintro _ ⟨f,g,rfl⟩
  exact ⟨_,_,(restrict_eq _ _ _).trans (congrArg law (pull_comp A f g u v))⟩

theorem Restricts.trans (h : Restricts A B) (k : Restricts B C) : Restricts A C := by
  have he : changes B r s ⊆ lawClosure (changes A r s) := by
    rintro _ ⟨f,g,rfl⟩
    exact h.pull_right f g
  exact mem_lawClosure.mpr fun u hu ↦ mem_lawClosure.mp k u (subset_lawClosure_iff.mp he hu)

theorem orbit_restriction (f : Vec m →ₗ[ℂ] Vec n) (g : Vec q →ₗ[ℂ] Vec p)
    {z : Law (n+q)} (hz : z ∈ lawOrbit (law A)) :
    restrictLaw f g z ∈ changes A m p := by
  obtain ⟨e,he⟩ := hz
  let u := (front n q).comp (e.symm.toLinearMap.comp ((left n q).comp f))
  let v := g.comp ((back n q).comp (e.toLinearMap.comp (right n q)))
  have ht (x y) : z x y = e (law A (e.symm x) (e.symm y)) := by
    rw [he,e.apply_symm_apply,e.apply_symm_apply]
  refine ⟨u,v,LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
  rw [restrict_apply,ht,law_tensor,law_tensor,tensor_pull]
  rfl

theorem restricts_of_degenerates {A B : Projection n q}
    (h : Degenerates (law A) (law B)) : Restricts A B := by
  have he := map_closure _ (restrict_poly (LinearMap.id : End ℂ (Vec n))
    (LinearMap.id : End ℂ (Vec q))) (fun _ ha ↦ orbit_restriction _ _ ha) h
  rwa [restrict_eq,pull_id] at he

end FiniteHilbert.SymSq
