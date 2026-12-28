import FiniteHilbert.LongScalarTangent

/-!
# Products with two transverse factors ignore higher terms

Each transverse factor kills the entire d-th power. In the difference
of products one such factor remains, multiplied by a term of order d.
-/

noncomputable section
open HilbertModality Module FiniteHilbert.ScalarTail
open HilbertModality.Binary (Gen)
namespace FiniteHilbert.LongScalar

variable {d e : ℕ}
variable {A : LocalModel} {x y X Y : A.carrier} {s t : Coeff}

theorem Kills.smul {u : A.carrier} (h : Kills A d u) (c : ℂ) : Kills A d (c • u) := by
  intro z hz
  rw [smul_mul_assoc,h _ hz,smul_zero]

theorem two_transverse (hd : 2 ≤ d) (hx : x ∈ maximal A) (hX : X ∈ maximal A)
    (hy : y ∈ maximal A) (hk : Kills A d y) (hK : Kills A d Y)
    (hu : X-x ∈ maximal A^2) (hv : Y-y ∈ maximal A^2) :
    Y^2 * X^(d-2) = y^2 * x^(d-2) := by
  have he : (Y-y)*X^(d-2) ∈ maximal A^d := by
    have hm := Ideal.mul_mem_mul hv (Ideal.pow_mem_pow hX (d-2))
    rwa [← pow_add,show 2+(d-2) = d by omega] at hm
  have hf : y * (X^(d-2)-x^(d-2)) ∈ maximal A^d := by
    have hm := Ideal.mul_mem_mul hy (Terminal.power_difference hX hx hu (d-2))
    rwa [← pow_succ',show d-2+1+1 = d by omega] at hm
  linear_combination hK _ he + hk _ he + hk _ hf

theorem affine_product (hd : 2 ≤ d) (h : Adapted A x y d e) (hX : X ∈ maximal A)
    (hY : Y ∈ maximal A) (hK : Kills A d Y) {a b c : ℂ}
    (hu : X-(a • x+b • y) ∈ maximal A^2) (hv : Y-c • y ∈ maximal A^2)
    (z : ℂ) :
    Y^2 * (X+z • Y)^(d-2) = (c • y)^2 * (a • x + (b+c*z) • y)^(d-2) := by
  apply two_transverse hd (linear_mem h.gen _ _)
    ((maximal A).add_mem hX (by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hY))
    (by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ h.gen.right) (h.kills.smul c) hK _ hv
  have he := (maximal A ^ 2).restrictScalars ℂ |>.smul_mem z hv
  have he' : z • (Y-c • y) ∈ maximal A^2 := he
  rw [show X+z • Y-(a • x+(b+c*z) • y) = X-(a • x+b • y)+z • (Y-c • y) by
    rw [add_smul,smul_sub,smul_smul,mul_comm c z]; abel]
  exact Ideal.add_mem _ hu he'

end FiniteHilbert.LongScalar
