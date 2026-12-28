import FiniteHilbert.QuadraticPerturbation
import FiniteHilbert.RectangularOrder

/-! On equal dimensions, rectangular comparison gives precisely the orbit order. -/
noncomputable section
open HilbertModality HilbertModality.Quad Module
namespace FiniteHilbert.SymSq

variable {n q m p r s : ℕ} {A : Projection n q} {B : Projection m p} {C : Projection r s}

theorem pull_specializes (A : Projection n q) (f : End ℂ (Vec n)) (g : End ℂ (Vec q)) :
    Degenerates (law A) (law (pull A f g)) := by
  have hs := closure_of_curve (S := lawOrbit (law A)) (pull_curve A f g)
    (((perturb_good f).and (perturb_good g)).mono fun _ ht ↦ pull_invertible A ht.1 ht.2) 0
  simpa only [perturb,zero_smul,sub_zero] using hs

theorem Restricts.degenerates {A B : Projection n q} (h : Restricts A B) :
    Degenerates (law A) (law B) := by
  have hs : changes A n q ⊆ lawClosure (lawOrbit (law A)) := by
    rintro _ ⟨f,g,rfl⟩
    exact pull_specializes A f g
  exact mem_lawClosure.mpr fun u hu ↦ mem_lawClosure.mp h u (subset_lawClosure_iff.mp hs hu)

theorem restricts_iff {A B : Projection n q} :
    Restricts A B ↔ Degenerates (law A) (law B) :=
  ⟨Restricts.degenerates,restricts_of_degenerates⟩

end FiniteHilbert.SymSq
