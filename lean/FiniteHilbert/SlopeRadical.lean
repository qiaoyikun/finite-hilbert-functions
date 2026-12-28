import FiniteHilbert.SlopeEquation
import FiniteHilbert.ChartFiberCount

/-! The quadratic expression in the label and reconstruction from a centred square. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}
variable {x y : ℂ} {s : Vec 4} {t : Parameter}
variable {k : Subfield ℂ}
open Parameters Descent
open IntermediateField Module
variable {r z : ℂ} {σ : ℂ ≃+* ℂ} {E : IntermediateField k ℂ}

def delta (r : K) := -27-64*r

def radical (z : K) := 27*z*(z^2-1)/q z

def SquareDelta (k : Subfield ℂ) (r : ℂ) : Prop := ∃ d ∈ k, d^2 = delta r

theorem radical_sq (ht : t.val = some r) (h : z+1 ∈ fiber t) :
    radical z ^ 2 = delta r := by
  have he := (finite_label _ _).mp ((show label (z+1) = t.val from h).trans ht)
  have hn := equation_denominator he
  rw [radical,div_pow,div_eq_iff (pow_ne_zero 2 hn),delta]
  unfold equation at he
  linear_combination he - 27 * difference z

theorem reconstruct (ht : t.val = some r) (h : z+1 ∈ fiber t) :
    radical z * (1-9*z^2)/(27*(z^2-1)) = z := by
  have he := (finite_label _ _).mp ((show label (z+1) = t.val from h).trans ht)
  obtain ⟨_,h₁,h₂⟩ := centered_good (mem_fiber.mp h).choose
  have hn : z^2-1 ≠ 0 := by
    rw [show z^2-1 = (z+1)*(z-1) by ring]
    exact mul_ne_zero h₁ h₂
  change (27*z*(z^2-1)/q z) * q z / _ = z
  rw [div_mul_cancel₀ _ (equation_denominator he),
    div_eq_iff (mul_ne_zero (by norm_num) hn)]
  ring

theorem delta_iff (ht : t.val = some r) (h : z+1 ∈ fiber t) :
    SquareDelta k r ↔ radical z ∈ k := by
  refine ⟨?_,fun hm ↦ ⟨_,hm,radical_sq ht h⟩⟩
  rintro ⟨d,hd,he⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((radical_sq ht h).trans he.symm) with eq|eq
  · exact eq.symm ▸ hd
  exact eq.symm ▸ k.neg_mem hd

end FiniteHilbert.Segre.Four.Chart
