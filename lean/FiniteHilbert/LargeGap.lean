import FiniteHilbert.LargeCenter
import FiniteHilbert.TwoCenters
import FiniteHilbert.FiveMirrors

/-!
# The remaining two-weight configurations in dimension four

When the first drop is maximal, two letters at its center force
reflection of the other letter weights. A competing drop of size
three would then require five distinct letter eigenvalues.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

variable {n : ℕ} {T : Square n} {a : ℂ}

variable {H : HF} (hd : lastDegree H = 2) (h : 2 ≤ lastDegree H)
include hd

theorem other_small (k : Subfield ℂ) (T : Square (embDim H)) (hn : embDim H = 4)
    {t : ℂ} (ht : mult T t = 2)
    (he : 20 ≤ trSize k (Flow.entries T) + 2*finrank ℂ ((induced h T).eigenspace t))
    {s : ℂ} (hh : s ≠ t) : finrank ℂ ((induced h T).eigenspace s) ≤ 2 := by
  have h₀ : monomialCount (embDim H) (lastDegree H) = 10 := by rw [hn,hd]; rfl
  have hn' := mult_rank T t
  have hu := one_large hd h k T hn ht.ge (by omega) hh
  have hv := one_large hd h k T hn ht.ge (by omega)
    (show 2*s-t ≠ t by intro e; exact hh (by linear_combination e/2))
  obtain ⟨W,hw,hm,hz,hs⟩ := other_weight hd h T hh.symm
  rw [ht] at hs hm
  rcases Nat.eq_zero_or_pos (mult T (2*s-t)) with hl|hl
  · have := form_two hw (by omega) (by omega)
    omega
  have hr : Reflects T t := symmetric_spectrum hd h k T (by omega)
  have hx : mult T s = 0 := by
    by_contra! hnz
    have := five_mirrors T hn hh hr (by omega) (Nat.pos_of_ne_zero hnz)
    omega
  have := form_one hw (by omega) (by omega)
  omega

theorem other_three (k : Subfield ℂ) (T : Square (embDim H)) (hn : embDim H = 4)
    {t : ℂ} (ht : mult T t = 3)
    (he : 19 ≤ trSize k (Flow.entries T) + 2*finrank ℂ ((induced h T).eigenspace t))
    {s : ℂ} (hh : s ≠ t) : finrank ℂ ((induced h T).eigenspace s) ≤ 3 := by
  have hu := one_large hd h k T hn (by omega : 2 ≤ mult T t) he hh
  obtain ⟨W,hw,hm,hz,hs⟩ := other_weight hd h T hh.symm
  rw [ht] at hs hm
  rcases Nat.eq_zero_or_pos (mult T (2*s-t)) with hl|hl
  · have := form_two hw (by omega) (by omega)
    omega
  have hb := triangle_bound (part hw) false
  have hc := triangle_count (finrank ℂ W)
  rw [show finrank ℂ W = 0 by omega] at hc hb
  omega

theorem large_pair (k : Subfield ℂ) (T : Square (embDim H)) (ht : ¬ Scalar T)
    (hn : embDim H = 4) (hb : ∃ b, 2 ≤ mult T b) (t s : ℂ)
    (hv : remainder (induced h T) t s ≤ finrank ℂ ((induced h T).eigenspace t)) :
    trSize k (Flow.entries T) + finrank ℂ ((induced h T).eigenspace t) +
      remainder (induced h T) t s ≤ 18 := by
  have hx : monomialCount (embDim H) (lastDegree H) = 10 := by rw [hn,hd]; rfl
  by_contra! he
  have hu : 19 ≤ trSize k (Flow.entries T) + 2*finrank ℂ ((induced h T).eigenspace t) :=
    by omega
  have hc := big_center hd h k T hn hb t hu
  by_cases hh : s = t
  · subst s
    exact he.not_ge (large_repeat hd h k T hn hc)
  have h₀ := remainder_le (induced h T) t s
  have h₁ := one_large hd h k T hn hc hu hh
  have h₂ : trSize k (Flow.entries T) + 2*finrank ℂ ((induced h T).eigenspace s) < 19 := by
    by_contra! hl
    have := big_center hd h k T hn hb s hl
    omega
  have h₃ : 20 ≤ trSize k (Flow.entries T) + 2*finrank ℂ ((induced h T).eigenspace t) :=
    by omega
  have hc' := mult_rank T t
  have hr : 0 < shiftRank T t := rank_pos ht (t/2)
  have hd' := cost hd h k T t
  have hu' := codim hd h T ht t
  rcases show mult T t = 2 ∨ mult T t = 3 by omega with hm|hm
  · have := other_small hd h k T hn hm h₃ hh
    have hk := shifted_cost k T t
    rw [show embDim H^2 = 16 by rw [hn]; decide,
      show embDim H - shiftRank T t = 2 by omega] at hk
    omega
  have := other_three hd h k T hn hm hu hh
  have hk := shifted_cost k T t
  rw [show embDim H^2 = 16 by rw [hn]; decide,
    show embDim H - shiftRank T t = 3 by omega] at hk
  omega

end FiniteHilbert.Terminal.Quadrics
