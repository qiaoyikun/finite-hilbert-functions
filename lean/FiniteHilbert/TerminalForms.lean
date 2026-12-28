import FiniteHilbert.TerminalTrunc
import HilbertModality.CubicHyperplane
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Homogeneous coefficients on the truncation

For i at most the cutoff degree, the i-th component of any lift is
independent of the lift. Evaluation separates the last layer.
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial
namespace FiniteHilbert.Terminal

variable {H : HF} {i : ℕ}

theorem projects (z : Trunc H) : ∃ p, proj H p = z :=
  Ideal.Quotient.mkₐ_surjective ℂ (cutoff H) z

theorem lift_component (hi : i ≤ lastDegree H) {p q : Poly (embDim H)}
    (he : proj H p = proj H q) : homogeneousComponent i p = homogeneousComponent i q := by
  rw [← sub_eq_zero,← map_sub]
  have h : p-q ∈ cutoff H := Ideal.Quotient.eq.mp he
  exact component_zero_of_mem_variable_power h (by omega)

def part (hi : i ≤ lastDegree H) : Trunc H →ₗ[ℂ] Poly (embDim H) where
  toFun z := homogeneousComponent i (projects z).choose
  map_add' x y := by
    rw [← map_add]
    exact lift_component hi (by rw [(projects _).choose_spec,map_add,
      (projects _).choose_spec,(projects _).choose_spec])
  map_smul' c x := by
    change _ = c • homogeneousComponent i (projects x).choose
    rw [← map_smul]
    exact lift_component hi (by rw [(projects _).choose_spec,map_smul,(projects _).choose_spec])

theorem part_proj (hi : i ≤ lastDegree H) (p : Poly (embDim H)) :
    part hi (proj H p) = homogeneousComponent i p :=
  lift_component hi (projects (proj H p)).choose_spec

theorem last_recover (z : W H) :
    proj H (part (le_refl (lastDegree H)) z.val) = z.val := by
  obtain ⟨p,hp,he⟩ := PlaneCubic.top (H := H) rfl z.property
  rw [← he,part_proj,homogeneousComponent_of_mem hp,if_pos rfl]

def sample (v : Vec (embDim H)) : Dual ℂ (W H) :=
  (aeval v).toLinearMap.comp ((part (le_refl (lastDegree H))).comp (W H).subtype)

theorem sample_separates {z w : W H} (h : ∀ v, sample (H := H) v z = sample (H := H) v w) :
    z = w := by
  apply Subtype.ext
  rw [← last_recover z,← last_recover w]
  apply congrArg
  apply MvPolynomial.funext
  intro v
  exact h v

def linearForm {n : ℕ} (x : Vec n) : Poly n := ∑ i, x i • MvPolynomial.X i

theorem linearForm_homogeneous {n : ℕ} (x : Vec n) :
    (linearForm x).IsHomogeneous 1 := by
  apply (homogeneousSubmodule (Fin n) ℂ 1).sum_mem
  exact fun i _ ↦ (homogeneousSubmodule (Fin n) ℂ 1).smul_mem _ (isHomogeneous_X ℂ i)

theorem linearForm_proj (x : Vec (embDim H)) : proj H (linearForm x) = lin H x := by
  conv_rhs => rw [← expand x]
  simp only [linearForm,map_sum,map_smul,lin_basis]
  rfl

end FiniteHilbert.Terminal
