import FiniteHilbert.CommonRadical

/-! Comparing a ternary restriction of a quaternary pencil with an adjoined class. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.SingularPencil
open FiniteHilbert.SingularPencil.FourVariables
namespace FiniteHilbert.Segre.Four

open scoped Classical
open HilbertModality.Conics FiniteHilbert.Pencils

variable {A : Projection 4 2} {B : Projection 3 2} {i : Fin 8} {x : Classes [1,4,2]}

theorem section_iff (ha : law A ∈ orbit x)
    (hb : law B ∈ orbit (outputDiagram (Fixed.pencils.enum i))) :
    old i ≤ x ↔ Restricts A B := by
  obtain ⟨C,hc⟩ := projection_in_orbit (old i)
  have h := (adjoin_spec (m := 4) (by decide) (by decide) (by decide)
    (outputDiagram (Fixed.pencils.enum i))).1.any hb hc
  rw [le_restricts ha hc]
  exact ⟨fun t ↦ t.trans h.backward,fun t ↦ t.trans h.forward⟩

theorem section_of (ha : law A ∈ orbit x)
    (f : Vec 3 →ₗ[ℂ] Vec 4) (g : End ℂ (Vec 2))
    (h : ∀ v, two (g (tensor A (f v) (f v))) = shape i (coords v)) :
    old i ≤ x := by
  obtain ⟨B,_,hB,hb⟩ := output_witness i
  have he : pull A f g = B := by
    apply squares_ext
    intro v
    apply two.injective
    rw [← tensor_apply,tensor_pull,h,← hB,LinearEquiv.symm_apply_apply]
  rw [section_iff ha hb,← he]
  exact Restricts.of_pull _ _ _

theorem section_test {P : Conics.Pair → ℂ} (hp : Test P)
    (ha : law A ∈ orbit x) (h : old i ≤ x)
    (hz : ∀ (f : Vec 3 →ₗ[ℂ] Vec 4) (g : End ℂ (Vec 2)),
      P (outputFamily (law (pull A f g))) = 0) : P (shape i) = 0 := by
  obtain ⟨B,_,hB,hb⟩ := output_witness i
  have he : outputFamily (law B) = shape i := by
    funext w
    dsimp only [outputFamily]
    rw [law_apply B,Quad.front_left,Quad.back_right,hB w]
  rw [← he]
  exact zero_of_restriction ((section_iff ha hb).mp h) (hp.poly outputFamily_poly) hz

end FiniteHilbert.Segre.Four
