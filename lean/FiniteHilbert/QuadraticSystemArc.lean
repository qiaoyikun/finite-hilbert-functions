import FiniteHilbert.SquareRestriction

/-! Read the constant term of a quadratic arc of ordered restrictions. -/
noncomputable section
open HilbertModality Module LinearMap Filter
open FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Compression

variable {n m r k : ℕ} {A : Projection n k} {B : Projection m k} {D : Projection r k}

theorem quadratic_arc (B C D : Projection m k) :
    Arc (fun t : ℂ ↦ B + t • C + t^2 • D) := by
  intro x y i
  exact ((ScalarCurve.const (tensor B x y i)).add
    (ScalarCurve.param.mul (ScalarCurve.const (tensor C x y i)))).add
      ((ScalarCurve.param.pow 2).mul (ScalarCurve.const (tensor D x y i)))

theorem cut_constant (C D : Projection m k)
    (h : ∀ t : ℂ, t ≠ 0 → Cut A (B + t • C + t^2 • D)) : Cut A B := by
  simpa only [zero_smul,zero_pow (by decide : 2 ≠ 0),add_zero] using
    cut_arc (quadratic_arc B C D) ((eventually_cofinite_ne 0).mono h) 0

end FiniteHilbert.Segre.Compression
