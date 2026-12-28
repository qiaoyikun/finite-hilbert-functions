import FiniteHilbert.MirrorRecord
import FiniteHilbert.ShiftRankSum

/-!
# Equality at a quadratic weight reflects the letter spectrum
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

variable {n : ℕ} {T : Square n} {a : ℂ}

/-- Multiplicity on letters, indexed by twice the eigenvalue. -/
def mult (T : Square n) (s : ℂ) := nullity (letters T - (s/2) • 1)

theorem mult_rank (T : Square n) (s : ℂ) : shiftRank T s + mult T s = n :=
  rank_identity T s

theorem shift_plus (T : Square n) (t s : ℂ) :
    factor (letters T - (t/2) • 1) ((s-t)/2) = letters T - (s/2) • 1 := by
  unfold factor
  rw [sub_sub,← add_smul,show t/2+(s-t)/2=s/2 by ring]

theorem shift_minus (T : Square n) (t s : ℂ) :
    factor (letters T - (t/2) • 1) (-((s-t)/2)) =
      letters T - ((2*t-s)/2) • 1 := by
  unfold factor
  rw [sub_sub,← add_smul,show t/2 + -((s-t)/2)=(2*t-s)/2 by ring]

theorem mirror_matrix (k : Subfield ℂ) (T : Square n) {t s : ℂ} (hs : s ≠ t) :
    2*(trSize k (Flow.entries T) + 2*size (letters T - (t/2) • 1) false) +
      shiftRank T t + 2*((mult T s)^2+(mult T (2*t-s))^2) +
      mult T s + mult T (2*t-s) ≤
    4*monomialCount n 2 + 4*(mult T s * mult T (2*t-s))+4 := by
  have ha : (s-t)/2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hs) two_ne_zero
  obtain ⟨Z,hz,hr,hb⟩ := ambient_pair (vectorTransport n) (letters T - (t/2) • 1) ha
  rw [shift_plus,shift_minus,Module.finrank_pi,Fintype.card_fin] at hb
  have he := entries_bound k hz hr
  have hn := twice n
  unfold shiftRank mult
  omega

variable {H : HF} (hd : lastDegree H = 2) (h : 2 ≤ lastDegree H)
include hd

theorem mirror_cost (k : Subfield ℂ) (T : Square (embDim H)) {t s : ℂ} (hs : s ≠ t) :
    2*(trSize k (Flow.entries T) + 2*finrank ℂ ((induced h T).eigenspace t)) +
      shiftRank T t + 2*((mult T s)^2+(mult T (2*t-s))^2) +
      mult T s + mult T (2*t-s) ≤
    4*monomialCount (embDim H) (lastDegree H) + 4*(mult T s * mult T (2*t-s))+4 := by
  have := mirror_matrix k T hs
  have := eigenspace_size hd T t h
  have := congrArg (monomialCount (embDim H)) hd
  omega

theorem opposite_bound (k : Subfield ℂ) (T : Square (embDim H)) {t s : ℂ} (hs : s ≠ t) :
    2*(trSize k (Flow.entries T) + 2*finrank ℂ ((induced h T).eigenspace t)) +
      shiftRank T t + 2*mult T s ≤
    4*monomialCount (embDim H) (lastDegree H) + 4 := by
  have := mirror_cost hd h k T hs
  have := penalty (mult T s) (mult T (2*t-s))
  omega

theorem reflects (k : Subfield ℂ) (T : Square (embDim H)) {t : ℂ}
    (he : 4*monomialCount (embDim H) (lastDegree H) + 2 ≤
      2*(trSize k (Flow.entries T) + 2*finrank ℂ ((induced h T).eigenspace t)) +
        shiftRank T t) {s : ℂ} (hs : s ≠ t) (hp : 0 < mult T s) :
    mult T s = 1 ∧ mult T (2*t-s) = 1 := by
  have := mirror_cost hd h k T hs
  exact penalty_zero hp (by omega)

end FiniteHilbert.Terminal.Quadrics
