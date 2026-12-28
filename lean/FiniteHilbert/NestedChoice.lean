import FiniteHilbert.JointAvoidance
import FiniteHilbert.MinorRowLinear

/-! Choose rows realizing two nonvanishing conditions on nested subsets. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}
variable {k : ℕ} {T : Op K n}

theorem nested_choice [Infinite K] {m : ℕ} (T : Op K n) {e : Fin k → Fin m}
    (he : Function.Injective e) (l : Fin k → Cov K n) (w : Fin m → Cov K n)
    (M N : Submodule K K[X]) (h : ∃ v, operatorMinor T v l ∉ M)
    (g : ∃ v, operatorMinor T v w ∉ N) :
    ∃ v, operatorMinor T (v ∘ e) l ∉ M ∧ operatorMinor T v w ∉ N := by
  let A : Bool → (Fin m → Fin n → K) → K[X]
    | false => fun v ↦ operatorMinor T (v ∘ e) l
    | true => fun v ↦ operatorMinor T v w
  let B : Bool → Submodule K K[X] | false => M | true => N
  have lin (b : Bool) : SeparatelyLinearOrConstant K (A b) := by
    intro v i
    cases b with
    | true => exact Or.inl (linear_row T v w i)
    | false =>
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hi
        obtain ⟨f,hf⟩ := linear_row T (v ∘ e) l j
        exact Or.inl ⟨f,fun x ↦ by simp only [A,Function.update_comp_eq_of_injective v he,hf]⟩
      exact Or.inr fun x ↦ by simp only [A,Function.update_comp_eq_of_notMem_range v x hi]
  have hne (b : Bool) : ∃ v, A b v ∉ B b := by
    cases b with
    | true => exact g
    | false =>
      obtain ⟨u,hu⟩ := h
      refine ⟨Function.extend e u 0,?_⟩
      have heq : Function.extend e u 0 ∘ e = u := funext fun i ↦ he.extend_apply _ _ _
      simpa only [A,B,heq] using hu
  obtain ⟨v,hv⟩ := joint A B lin hne
  exact ⟨v,hv false,hv true⟩

end FiniteHilbert.PencilIndex
