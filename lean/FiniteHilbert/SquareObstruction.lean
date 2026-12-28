import FiniteHilbert.TernarySectionTest
import FiniteHilbert.PencilSectionForm
import FiniteHilbert.ChainLabels
import FiniteHilbert.TwinBlocks

/-! The ternary minor determinant vanishes on every pullback of a pencil with a square. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.SingularPencil
open FiniteHilbert.SingularPencil.FourVariables
namespace FiniteHilbert.Segre.Four

open scoped Classical
open HilbertModality.Conics FiniteHilbert.Pencils

variable {A : Projection 4 2} {x : Classes [1,4,2]}

theorem section_square (l : Dual ℂ (Vec 4)) (hs : ∀ u, tensor A u u 1 = (l u)^2)
    (f : Vec 3 →ₗ[ℂ] Vec 4) (g : End ℂ (Vec 2)) :
    squareTest (outputFamily (law (pull A f g))) = 0 := by
  obtain ⟨a,b,hn,hg⟩ := orthogonal (g ![1,0] 0) (g ![1,0] 1)
  refine square_vanish _ (c := combine g a b ![0,1]) hn
    (l.comp (f.comp coords.symm.toLinearMap)) ?_
  intro v
  rw [section_form,expand_pair,show combine g a b ![1,0] = 0 from hg,hs,mul_zero,zero_add]
  exact mul_comm _ _

theorem square_excludes (ha : law A ∈ orbit x) (l : Dual ℂ (Vec 4))
    (hs : ∀ u, tensor A u u 1 = (l u)^2)
    (i : Fin 8) (hi : i ∈ [0,1,3,5]) : ¬old i ≤ x :=
  fun h ↦ square_test.nonzero i hi (section_test square_poly ha h (section_square l hs))

theorem nine_model : law (twin 0 0 0 1 1 1) ∈ orbit (discrete 9) := by
  have hr : Records (piece 1 1 1) [(0,1),(2,1)] := by
    simpa [one_add_one_eq_two] using piece_roots 1 (one_ne_zero : (1 : ℂ) ≠ 0)
  exact (twin_fits (piece_scalar 0) hr).row9 (by norm_num)

theorem nine_excludes : ¬old 5 ≤ discrete 9 := by
  refine square_excludes nine_model
    ((LinearMap.proj 2 : Dual ℂ (Vec 4)) + (LinearMap.proj 3 : Dual ℂ (Vec 4))) ?_ 5 (by decide)
  intro u
  simp [tensor_twin,lower]
  ring

end FiniteHilbert.Segre.Four
