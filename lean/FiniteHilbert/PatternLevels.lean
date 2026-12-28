import FiniteHilbert.TupleCard
import FiniteHilbert.TupleSections
import FiniteHilbert.AlgebraicPoints

/-!
# The size of each parameter level of a diagram pattern

The coefficient tuple identifies each level with a point-rank level.
An infinite family has |k| algebraic members. Rank one occurs exactly
when there is a transcendental number over k and the family is infinite.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Parameters
namespace FiniteHilbert.Diagrams

variable {H : HF} {n : ℕ} {P : (Fin n → Classes H) → Prop} {k : Subfield ℂ}

theorem codeSet_infinite :
    (codeSet P).Infinite ↔ Infinite {x // P x} :=
  Set.infinite_coe_iff.symm.trans
    (Equiv.Set.imageOfInjOn tupleCode {x | P x} tupleCode_injective.injOn).infinite_iff.symm

theorem positive_continuum (hs : Preserved k P) {r : ℕ}
    (hr : 0 < r) (hn : (atRank k P r).Nonempty) : Nonempty (atRank k P r ≃ ℂ) := by
  obtain ⟨x,hx,he⟩ := hn
  obtain ⟨e⟩ := hs.code_stable.positive_equiv hr
    ⟨_,⟨x,hx,rfl⟩,(tupleCode_rank k x).trans he⟩
  exact ⟨(rankEquiv tupleCode_injective (tupleCode_rank k) {x | P x} r).trans e⟩

theorem rank_one_iff (hp : Testable P) (hs : Preserved k P) :
    (atRank k P 1).Nonempty ↔ Infinite {x // P x} ∧ Available k 1 := by
  rw [← pattern_over hp hs,positive_dimension_iff (testable_codes.mp hp),codeSet_infinite]

theorem positive_over (hp : Testable P) (hs : Preserved k P) :
    (∃ x, P x ∧ 0 < parameters k x) ↔ Infinite {x // P x} ∧ Available k 1 := by
  rw [← rank_one_iff hp hs]
  exact ⟨fun ⟨_,hx,h⟩ ↦ lower_level hp hs hx h,
    fun ⟨x,hx,he⟩ ↦ ⟨x,hx,he.symm ▸ Nat.zero_lt_one⟩⟩

theorem positive_iff_infinite [Countable k] (hp : Testable P) (hs : Preserved k P) :
    (∃ x, P x ∧ 0 < parameters k x) ↔ Infinite {x // P x} := by
  rw [positive_over hp hs,and_iff_left (available_countable k _)]

theorem zero_over (hp : Testable P) (hs : Preserved k P)
    (hi : Infinite {x // P x}) : Nonempty (atRank k P 0 ≃ k) := by
  obtain ⟨e⟩ := hs.code_stable.zero_equiv (Set.empty_subset _)
    (testable_codes.mp hp) (codeSet_infinite.mpr hi)
  exact ⟨(rankEquiv tupleCode_injective (tupleCode_rank k) {x | P x} 0).trans e⟩

theorem zero_infinite [Countable k] (hp : Testable P) (hs : Preserved k P)
    (hi : Infinite {x // P x}) : Nonempty (atRank k P 0 ≃ ℕ) := by
  obtain ⟨e⟩ := zero_over hp hs hi
  exact (nonempty_equiv_of_countable (α := k) (β := ℕ)).map e.trans

end FiniteHilbert.Diagrams
