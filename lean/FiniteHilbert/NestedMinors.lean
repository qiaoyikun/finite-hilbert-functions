import FiniteHilbert.ReplacedRow
import FiniteHilbert.BorderedOperator

/-! A product identity for two minors with nested rows. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}
variable {k : ℕ} {T : Op K n}

theorem nested_product (T : Op K n) (p : K[X])
    (h : ∀ (u : Fin (k+1) → Fin n → K) l, p ∣ operatorMinor T u l)
    (v : Fin (k+2) → Fin n → K) (l : Fin k → Cov K n) (w : Fin (k+2) → Cov K n) :
    p*p ∣ operatorMinor T (v ∘ Fin.succ ∘ Fin.succ) l * operatorMinor T v w := by
  let u := v ∘ Fin.succ
  let D := Matrix.of fun i b ↦ extend (w b) (relation T (v i))
  let c : Fin (k+2) → K[X] := Fin.cons 0 (signedMinor T u l)
  let i : Fin (k+2) := Fin.succ 0
  have hc : c i = operatorMinor T (v ∘ Fin.succ ∘ Fin.succ) l := by
    dsimp only [c,i]
    rw [Fin.cons_succ,signed_zero]
    rfl
  rw [← hc]
  refine replaced_row D c i p (fun b ↦ ?_) (fun b ↦ ?_)
  · rw [Fin.sum_univ_succ]
    simp only [c,Fin.cons_zero,zero_mul,zero_add,Fin.cons_succ]
    change p ∣ ∑ j, signedMinor T u l j * extend (w b) (relation T (u j))
    rw [bordered]
    exact h _ _
  exact h (v ∘ i.succAbove) (w ∘ b.succAbove)

end FiniteHilbert.PencilIndex
