import FiniteHilbert.AdjacentCubic

/-!
# Coefficients needed on a cyclic space

Only nonadjacent entries at and above the diagonal of the even
rows are prescribed. The equation determines all the other rows.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

variable {v : V} {n : ℕ}

def chosen (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦
    p.1.val % 2 = 0 ∧ p.1.val ≤ p.2.val ∧ p.2.val ≠ p.1.val+1

theorem chosen_small : (chosen 4).card = 4 ∧ (chosen 5).card = 7 := by decide

namespace Solution

variable (C : Solution A t) [FiniteDimensional ℂ V]

theorem span_chain (hv : Cyclic A v) (hn : finrank ℂ V ≤ n)
    {y z : V} (h : ∀ j < n, C.val (chain A v j) y z = 0) (x : V) :
    C.val x y z = 0 := by
  apply C.on_span (S := chain A v '' Set.Iio n) _ (x := x) (by rw [hv.span hn]; trivial)
  rintro _ ⟨j,hj,rfl⟩
  exact h _ hj

theorem rows (hv : Cyclic A v) (hn : finrank ℂ V ≤ n)
    (h : ∀ p ∈ chosen n, C.val v (chain A v p.1.val) (chain A v p.2.val) = 0)
    (i : ℕ) (hi : i < n) (x : V) : C.val v (chain A v i) x = 0 := by
  induction i using Nat.strong_induction_on generalizing x with
  | h i ih =>
    have hl (j : ℕ) (hj : j < i) (y : V) := ih j hj (hj.trans hi) y
    rcases Nat.even_or_odd i with he|ho
    · have hh (j : ℕ) (hj : j < n) (hl : i ≤ j) (hne : j ≠ i + 1) :
          C.val v (chain A v i) (chain A v j) = 0 :=
        h (⟨i,hi⟩,⟨j,hj⟩) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,Nat.even_iff.mp he,hl,hne⟩)
      rw [← C.cycle]
      apply C.span_chain hv hn _ x
      intro j hj
      rw [C.cycle]
      rcases lt_or_ge j i with hji|hij
      · rw [C.last,hl _ hji]
      by_cases hj' : j = i+1
      · rw [hj']
        exact C.adjacent hl (hh i hi le_rfl (by omega)) he
      exact hh j hj hij hj'
    exact C.odd_row hl ho x

theorem controls (hv : Cyclic A v) (hn : finrank ℂ V ≤ n)
    (h : ∀ p ∈ chosen n, C.val v (chain A v p.1.val) (chain A v p.2.val) = 0)
    (x : V) : C.val x x x = 0 := by
  have he (i : ℕ) (y z : V) : C.val (chain A v i) y z = 0 := by
    induction i generalizing y z with
    | zero =>
      have hz : chain A v 0 = v := by simp [chain]
      rw [hz,C.first]
      apply C.span_chain hv hn _ y
      intro j hj
      rw [C.first,C.rows hv hn h _ hj]
    | succ i ih =>
      have he := C.equation (chain A v i) y z
      rw [ih,ih,ih,mul_zero,add_zero,add_zero] at he
      rw [chain_next]
      exact he
  exact C.span_chain hv hn (fun i _ ↦ he i x x) x

end Solution

end FiniteHilbert.Terminal.Cubic
