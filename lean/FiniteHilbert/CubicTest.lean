import FiniteHilbert.SimpleCubic
import FiniteHilbert.ThreeCyclic
import FiniteHilbert.CubicMatrixBound
import FiniteHilbert.OperatorCriterion

/-!
# The matrix estimate for all cubics in three or more variables

The plane cubic case splits into three ranks. An eigenspace of
dimension at least two on the letters limits the matrix parameters
to six. A cyclic operator gives two coefficients on cubics and a
matrix of full transcendence degree gives one.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Presentation FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal

variable {H : HF} {r j b : ℕ}

theorem plane_cubic_test (hd : lastDegree H = 3) (hn : embDim H = 3) :
    OperatorTest H 1 0 := by
  intro hd' T ht t
  rw [one_pow,one_mul,one_mul,congrArg (monomialCount (embDim H)) hd,
    show monomialCount (embDim H) 3 = 10 by rw [hn]; rfl]
  have h9 : embDim H ^ 2 = 9 := by rw [hn]; rfl
  have hb := (trSize_le ⊥ (Flow.entries_finite T)).trans (Flow.entries_size T)
  by_cases hg : trSize ⊥ (Flow.entries T) = embDim H ^ 2
  · have he := Cubic.eigenspace_size hd (hd' := hd')
      (Cubic.simple (by omega) hg t)
    omega
  by_cases hc : ∀ a, finrank ℂ ((Flow.letters T).eigenspace a) ≤ 1
  · have he := Cubic.eigenspace_size hd (hd' := hd')
      (Cubic.ternary_cyclic (by rw [Module.finrank_pi,Fintype.card_fin,hn]) hc t)
    omega
  push_neg at hc
  obtain ⟨a,ha⟩ := hc
  have he := Flow.eigenspace_cost ⊥ T a
  have h4 : 4 ≤ finrank ℂ ((Flow.letters T).eigenspace a)^2 := Nat.pow_le_pow_left ha 2
  have hh := Flow.eigenspace_bound hd' T ht t
  rw [(Flow.forms_size _ _).2,
    show monomialCount (embDim H) (lastDegree H) = 10 by rw [hn,hd]; rfl,
    show monomialCount (embDim H) (lastDegree H-1) = 6 by rw [hn,hd]; rfl] at hh
  omega

theorem all_cubic_test (hd : lastDegree H = 3) (hn : 3 ≤ embDim H) :
    OperatorTest H 1 0 := by
  rcases hn.eq_or_lt with he|he
  · exact plane_cubic_test hd he.symm
  intro hd' T ht t
  rw [one_pow,one_mul,one_mul,congrArg (monomialCount (embDim H)) hd,add_zero]
  exact Nat.add_le_add_right (Cubic.cost hd he hd' ⊥ ht t) _

end FiniteHilbert.Terminal
