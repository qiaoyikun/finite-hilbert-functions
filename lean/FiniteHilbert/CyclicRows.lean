import FiniteHilbert.CyclicVector

/-!
# Rows of a symmetric solution in a cyclic basis

Write vᵢ = Aⁱv. If all previous rows C(v,vⱼ,-) vanish, the entries
C(vₐ,vᵦ,-) with a+b=i alternate along this antidiagonal. Symmetry
then forces every odd row without any prescribed coefficients.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}
variable {v : V} {n : ℕ}

namespace Solution

variable (C : Solution A t)

theorem alternate (h : ∀ j < n, ∀ y, C.val v (chain A v j) y = 0)
    (a b : ℕ) (ha : a+b ≤ n) (y : V) :
    C.val (chain A v a) (chain A v b) y = (-1 : ℂ)^a * C.val v (chain A v (a+b)) y := by
  induction a generalizing b y with
  | zero =>
    rw [zero_add,pow_zero,one_mul]
    simp only [chain,pow_zero,Module.End.one_apply]
  | succ a ih =>
    have he := C.equation (chain A v a) (chain A v b) y
    have hz (z : V) := (ih b (by omega) z).trans
      (by rw [h (a+b) (by omega) z,mul_zero] :
        (-1 : ℂ)^a * C.val v (chain A v (a+b)) z = 0)
    rw [hz,hz,← chain_next,← chain_next,ih (b+1) (by omega),add_zero,mul_zero] at he
    rw [show a.succ + b = a + (b+1) by omega,pow_succ]
    linear_combination he

theorem odd_row (h : ∀ j < n, ∀ y, C.val v (chain A v j) y = 0)
    (ho : Odd n) (y : V) : C.val v (chain A v n) y = 0 := by
  have he := C.alternate h n 0 (by omega) y
  have hz : chain A v 0 = v := by simp [chain]
  rw [hz,add_zero,ho.neg_one_pow,C.first] at he
  linear_combination he / 2

end Solution

end FiniteHilbert.Terminal.Cubic
