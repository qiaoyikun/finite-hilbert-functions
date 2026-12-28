import FiniteHilbert.SevenCompare
import FiniteHilbert.StringCurves

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Seven
open Spine

structure PolyData (L : ℂ → Data) : Prop where
  a : ScalarCurve (fun t ↦ (L t).a)
  b : ScalarCurve (fun t ↦ (L t).b)
  c : ScalarCurve (fun t ↦ (L t).c)
  d : ScalarCurve (fun t ↦ (L t).d)
  u : ScalarCurve (fun t ↦ (L t).u)
  v : ScalarCurve (fun t ↦ (L t).v)
  w : ScalarCurve (fun t ↦ (L t).w)

variable {e m : ℕ} (B : BasisAt e m) {L : ℂ → Data}

theorem polyQ (h : PolyData L) (i : ℕ) : ScalarCurve (fun t ↦ (L t).Q i) := by
  match i with
  | 1 => exact h.a
  | 2 => exact h.b
  | 3 => exact h.c
  | 0 | _+4 => exact ScalarCurve.const 0

theorem polyU (h : PolyData L) (i : ℕ) : ScalarCurve (fun t ↦ (L t).U i) := by
  match i with
  | 1 => exact h.u
  | 2 => exact h.v
  | 3 => exact h.w
  | 0 | _+4 => exact ScalarCurve.const 0

theorem polyW (h : PolyData L) (p q : ℕ) : VecCurve (fun t ↦ W B (L t) p q) := by
  have hp := (polyQ h (q-1)).mul h.d
  by_cases hq : 0 < q
  · rcases lt_trichotomy (p+q) 3 with ht|ht|ht
    · simp only [W_low _ _ hq ht]
      exact VecCurve.const _
    · simp only [W_three _ _ hq ht]
      exact ((VecCurve.smul (polyQ h q) (VecCurve.const _)).add
        (VecCurve.smul hp (VecCurve.const _))).add (VecCurve.smul (polyU h q) (VecCurve.const _))
    rcases eq_or_lt_of_le (show 4 ≤ p+q from ht) with ht|ht
    · simp only [W_four _ _ hq ht.symm]
      exact VecCurve.smul hp (VecCurve.const _)
    simp only [W_stop _ _ hq ht]
    exact VecCurve.const _
  simp only [W,if_neg hq]
  exact VecCurve.const _

theorem polyR (h : PolyData L) (p q : ℕ) : VecCurve (fun t ↦ timesR B (L t) p q) := by
  by_cases hq : p = 0 ∧ q = 1
  · simp only [timesR,if_pos hq]
    exact VecCurve.smul h.d (VecCurve.const _)
  simp only [timesR,if_neg hq]
  exact VecCurve.const _

theorem poly (h : PolyData L) : PolynomialCurve (fun t ↦ law B (L t)) := by
  apply curve_on_basis B
  intro i j
  by_cases hi : i = .inr .r
  · subst i
    simp only [show B (.inr .r) = R B from rfl,law_R]
    exact polyR B h _ _
  by_cases hj : j = .inr .r
  · subst j
    simp only [comm B _ (B i),show B (.inr .r) = R B from rfl,law_R]
    exact polyR B h _ _
  simp only [law_basis B _ hi hj]
  exact polyW B h _ _

variable {s : ℕ} (B : FrameAt s)

theorem arc (hs : s+5 ≠ 6) {i j : Fin 14} (hi : s+5 = 5 → i ≠ 11)
    (M : ℂ → Data) (hp : PolyData M)
    (ht : ∀ t : ℂ, t ≠ 0 → Valid (M t) ∧ flags (s+5) (M t) = flags (s+5) (rep i))
    (h0 : M 0 = rep j) : Degenerates (table B i) (table B j) := by
  refine degenerates_of_curve (poly B hp) ?_ (by rw [h0];rfl)
  intro t h
  exact orbit_of_flags B hs hi (ht t h).1 (ht t h).2

end FiniteHilbert.Seven
