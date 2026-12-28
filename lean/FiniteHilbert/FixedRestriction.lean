import FiniteHilbert.RectangularOrder

/-! Rectangular restriction of any system of quadrics with a fixed basis in the output. -/
noncomputable section
open HilbertModality Module LinearMap Filter
open FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Compression

variable {n m r k : ℕ} {A : Projection n k} {B : Projection m k} {D : Projection r k}

def cuts (A : Projection n k) (m : ℕ) : Set (Law (m+k)) :=
  Set.range (fun f : Vec m →ₗ[ℂ] Vec n ↦ law (pull A f LinearMap.id))

def Cut (A : Projection n k) (B : Projection m k) :=
  law B ∈ lawClosure (cuts A m)

theorem Cut.of_pull (A : Projection n k) (f : Vec m →ₗ[ℂ] Vec n) :
    Cut A (pull A f LinearMap.id) := subset_lawClosure _ ⟨f,rfl⟩

theorem Cut.restricts (h : Cut A B) : Restricts A B :=
  lawClosure_mono (show cuts A m ⊆ changes A m k from by
    rintro _ ⟨f,rfl⟩
    exact ⟨f,LinearMap.id,rfl⟩) h

theorem Cut.pull (h : Cut A B) (f : Vec r →ₗ[ℂ] Vec m) :
    Cut A (SymSq.pull B f LinearMap.id) := by
  unfold Cut
  rw [← restrict_eq]
  apply map_closure _ (restrict_poly _ _) _ h
  rintro _ ⟨g,rfl⟩
  rw [restrict_eq,pull_comp]
  exact ⟨g.comp f,rfl⟩

theorem Cut.trans (h : Cut A B) (e : Cut B D) : Cut A D := by
  have ht : cuts B r ⊆ lawClosure (cuts A r) := by
    rintro _ ⟨g,rfl⟩
    exact h.pull g
  exact mem_lawClosure.mpr fun f hf ↦ mem_lawClosure.mp e f (subset_lawClosure_iff.mp ht hf)

end FiniteHilbert.Segre.Compression
