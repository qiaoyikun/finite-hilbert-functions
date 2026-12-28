import FiniteHilbert.OperatorIndex
import FiniteHilbert.PolynomialCovectors

/-! Allow arbitrary columns of covectors in the operator minor criterion. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}

variable {k : ℕ}

def operatorMinor (T : Op K n) (v : Fin k → Fin n → K)
    (l : Fin k → Dual K (Fin n → K)) : K[X] :=
  (Matrix.of fun i b ↦ extend (l b) (relation T (v i))).det

theorem eval_operatorMinor (T : Op K n) (v : Fin k → Fin n → K)
    (l : Fin k → Dual K (Fin n → K)) (z : K) :
    eval z (operatorMinor T v l) =
      (Matrix.of fun i b ↦ l b (z • v i - T (v i))).det := by
  change evalRingHom z (Matrix.det _) = _
  rw [RingHom.map_det]
  congr 1
  ext i b
  exact eval_relation _ _ _ _

theorem operatorMinor_proj (T : Op K n) (v : Fin k → Fin n → K) (I : Fin k → Fin n) :
    operatorMinor T v (fun i ↦ LinearMap.proj (I i)) = read (relation T ∘ v) I := by
  unfold operatorMinor read
  simp_rw [extend_proj]
  rfl

theorem operator_iff (T : Op K n) (j r : ℕ) :
    (∀ k ≤ n, ∀ (v : Fin k → Fin n → K) (l : Fin k → Dual K (Fin n → K)),
      X^r ∣ X^(j*(n-k)) * operatorMinor T v l) ↔ r ≤ finrank K (ker (T^j)) := by
  constructor
  · intro h
    apply Bound.le
    intro k hk v I
    rw [← operatorMinor_proj]
    exact h k hk _ _
  intro hr k _ v l
  let p : Col K n →ₗ[K[X]] Col K k := LinearMap.pi fun i ↦ extend (l i)
  exact alternates hr (Matrix.detRowAlternating.compLinearMap p) v

end FiniteHilbert.PencilIndex
