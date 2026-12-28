import FiniteHilbert.WeightCore
import FiniteHilbert.SimpleQuadraticImage
import FiniteHilbert.PairEvaluation

/-!
# Two quadratic weights of a cyclic four-letter operator
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

variable {n : ℕ} {T : Square n} {a : ℂ}

variable {H : HF} (hd : lastDegree H = 2) (h : 2 ≤ lastDegree H)
include hd

theorem high_pair (k : Subfield ℂ) (hn : embDim H = 4) (T : Square (embDim H))
    (hk : 15 ≤ trSize k (Flow.entries T)) (t s : ℂ)
    (hv : remainder (induced h T) t s ≤ finrank ℂ ((induced h T).eigenspace t)) :
    trSize k (Flow.entries T) + finrank ℂ ((induced h T).eigenspace t) +
      remainder (induced h T) t s ≤ 18 := by
  have hn' : embDim H ^ 2 = 16 := by rw [hn]; decide
  have h₀ := (trSize_le k (entries_finite T)).trans (entries_size T)
  have h₁ := cyclic_pair hd h T (thin_of_weight k hn hk) t s
  have h₂ := cost hd h k T t
  have hs : monomialCount (embDim H) (lastDegree H) = 10 := by rw [hn,hd]; rfl
  by_contra! hh
  have ht := multiple_weight hd h k hn T hk t (by omega)
  have hf : (support T).Finite := finite_weights T
  have hr := support_size T
  obtain ⟨Z,hz,he,hm⟩ := core_seed hf ht
  have hb := support_cost k hz hm
  have hne : s ≠ t := by
    rintro rfl
    have := no_repeat hd (T := T) (h := h) (by omega) s
    omega
  have hi := thin_of_weight k hn hk (t/2)
  rw [Module.End.eigenspace_def] at hi
  have hr' := rank_identity T t
  unfold nullity at hr'
  have ht' := remainder_le (induced h T) t s
  have hw := multiple_weight hd h k hn T hk s (by omega)
  obtain ⟨Y,hy,hy',he'⟩ := two_core_cost hf (by omega) ht hw hne
  have := support_cost k hy he'
  omega

theorem thin_pair (k : Subfield ℂ) (hn : embDim H = 4) (T : Square (embDim H))
    (hc : ∀ a, finrank ℂ ((letters T).eigenspace a) ≤ 1) (t s : ℂ)
    (hv : remainder (induced h T) t s ≤ finrank ℂ ((induced h T).eigenspace t)) :
    trSize k (Flow.entries T) + finrank ℂ ((induced h T).eigenspace t) +
      remainder (induced h T) t s ≤ 18 := by
  by_cases hk : 15 ≤ trSize k (Flow.entries T)
  · exact high_pair hd h k hn T hk t s hv
  have := cyclic_pair hd h T hc t s
  omega

end FiniteHilbert.Terminal.Quadrics
