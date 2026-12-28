import FiniteHilbert.DiagonalRecursion
import FiniteHilbert.CyclicVector
import FiniteHilbert.SignedForms

/-!
# One row determines a form subject to a quadratic equation on a cyclic space
-/
noncomputable section
open HilbertModality Module
open FiniteHilbert.Terminal.Cubic
namespace FiniteHilbert.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {v : V}

theorem chain_kills (hv : Cyclic A v) (f : Dual ℂ V)
    (hf : ∀ i, f (chain A v i) = 0) (x : V) : f x = 0 := by
  have he : Submodule.span ℂ (chain A v '' Set.Iio (finrank ℂ V)) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    exact hf i
  rw [hv.span le_rfl] at he
  exact he (Submodule.mem_top (x := x))

theorem row_kills (hv : Cyclic A v) (B : Bilin V)
    (hs : ∀ x y, B y x = B x y)
    (h : ∀ x y, B x y = 0 → B (A x) y = 0 → B x (A y) = 0 →
      B (A (A x)) y + 2*B (A x) (A y) + B x (A (A y)) = 0)
    (hz : ∀ x, B v x = 0) (x y : V) : B x y = 0 := by
  let P := fun i j ↦ B (chain A v i) (chain A v j)
  have hr : DiagonalRule P := by
    intro i j
    simp only [P,chain_next]
    exact h _ _
  have hu : ∀ j, P 0 j = 0 := by
    intro j
    simp [P,chain,hz]
  have hw : ∀ i, P i 0 = 0 := fun i ↦ (hs _ _).trans (hu i)
  have ht := table_zero hr hu hw
  rw [hs]
  apply chain_kills hv (B y)
  intro j
  rw [hs]
  exact chain_kills hv (B (chain A v j)) (ht j) y

end FiniteHilbert.Terminal.Quadrics
