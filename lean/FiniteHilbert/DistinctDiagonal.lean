import FiniteHilbert.DiagonalClasses
import FiniteHilbert.MonotoneCuts
import FiniteHilbert.SegreParameter

/-! No diagonal record with repeated roots specializes to a simple spectrum of the same size. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.Operator
namespace FiniteHilbert.Segre.Diagonal

open scoped Classical
open Four
variable {n j : ℕ} {u : Vec n} {t : ℂ} {x y : Classes [1,n,2]}
open SymSq Congruence RegularPencil

theorem injective_of_card (h : n ≤ (rootsOf (singles u)).card) : Function.Injective u := by
  rw [support] at h
  have he : (Finset.univ.image u).card = (Finset.univ : Finset (Fin n)).card :=
    le_antisymm Finset.card_image_le (by simpa using h)
  exact fun _ _ hn ↦ (Finset.card_image_iff.mp he) (Finset.mem_univ _) (Finset.mem_univ _) hn

theorem injective_of_le {v : Vec n} (hx : law (pencil u) ∈ orbit x)
    (hy : Represents (singles v) y) (hv : Function.Injective v) (he : y ≤ x) :
    Function.Injective u := by
  have h := Collision.support_le ((law_iff u x).mp hx) hy he
  rw [support_card hv] at h
  exact injective_of_card h

theorem injective_of_generic {v : Vec 4} {t : Four.Parameter}
    (h : law (pencil v) ∈ orbit (generic t)) : Function.Injective v :=
  injective_of_le h (simple_represents (roots_of_parameter t).choose_spec.1)
    (roots_of_parameter t).choose_spec.1 le_rfl

end FiniteHilbert.Segre.Diagonal
