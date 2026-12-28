import FiniteHilbert.RootMobius

/-! A three-point chart for four finite slopes, over the coefficient field. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}

def Good (l : K) := l ≠ 0 ∧ l ≠ 1 ∧ l ≠ 2

def slopes (l : K) : Fin 4 → K := ![0,1,2,l]

theorem good_iff : Good l ↔ Function.Injective (slopes l) := by
  constructor
  · rintro ⟨h₀,h₁,h₂⟩ i j
    fin_cases i <;> fin_cases j <;>
      norm_num [slopes,h₀,h₀.symm,h₁,h₁.symm,h₂,h₂.symm]
  intro h
  exact ⟨h.ne (show (3 : Fin 4) ≠ 0 by decide),h.ne (show (3 : Fin 4) ≠ 1 by decide),
    h.ne (show (3 : Fin 4) ≠ 2 by decide)⟩

omit [CharZero K] in
theorem injective_image {n : ℕ} {p q : Fin n → K} (h : Mobius p q)
    (hp : Function.Injective p) : Function.Injective q := by
  obtain ⟨A,B,C,D,hd,he⟩ := h
  intro i j hij
  have h₁ := he i
  rw [hij] at h₁
  apply hp
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (D*A-B*C)*(p i-p j) = 0 by
    linear_combination (D+p j*C)*h₁ - (D+p i*C)*(he j))).resolve_left (sub_ne_zero.mpr hd)

end FiniteHilbert.Segre.Four.Chart
