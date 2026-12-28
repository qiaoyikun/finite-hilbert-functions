import FiniteHilbert.EightCompare
import FiniteHilbert.StringCurves

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Eight

structure PolyData (L : ℂ → Coeff) : Prop where
  p : ScalarCurve (fun t ↦ (L t).p)
  q : ScalarCurve (fun t ↦ (L t).q)
  r : ScalarCurve (fun t ↦ (L t).r)
  a : ScalarCurve (fun t ↦ (L t).a)
  b : ScalarCurve (fun t ↦ (L t).b)
  k : ScalarCurve (fun t ↦ (L t).k)
  c : ScalarCurve (fun t ↦ (L t).c)
  d : ScalarCurve (fun t ↦ (L t).d)
  j : ScalarCurve (fun t ↦ (L t).j)

variable {e m : ℕ} (B : Frame e m) {L : ℂ → Coeff}

theorem polyW (h : PolyData L) (p q : ℕ) : VecCurve (fun t ↦ W B (L t) p q) := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    by_cases hq : q < 3
    · simp only [low _ _ hq]
      exact VecCurve.const _
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ q)
    simp only [high B _ p q]
    repeat' apply VecCurve.add
    · exact VecCurve.smul h.p (ih _ (by omega) _)
    · exact VecCurve.smul h.q (ih _ (by omega) _)
    · exact VecCurve.smul h.r (ih _ (by omega) _)
    · exact VecCurve.smul h.a (ih _ (by omega) _)
    · exact VecCurve.smul h.b (ih _ (by omega) _)
    · exact VecCurve.smul h.k (ih _ (by omega) _)
    · exact VecCurve.smul h.c (ih _ (by omega) _)
    · exact VecCurve.smul h.d (ih _ (by omega) _)
    · exact VecCurve.smul h.j (ih _ (by omega) _)

theorem poly (h : PolyData L) : PolynomialCurve (fun t ↦ law B (L t)) := by
  apply curve_on_basis B
  intro i j
  simp only [on_basis]
  exact polyW B h _ _

open Filter

theorem good_param : ∀ᶠ t : ℂ in cofinite, t ≠ 0 ∧ 1+4*t ≠ 0 := by
  rw [eventually_cofinite]
  apply (show ({0,-1/4} : Set ℂ).Finite by simp).subset
  intro t ht
  change ¬(t ≠ 0 ∧ 1+4*t ≠ 0) at ht
  push_neg at ht
  by_cases h : t = 0
  · exact .inl h
  exact .inr (show t = -1/4 by linear_combination (ht h)/4)

def Family (i j : Fin 9) : Prop :=
  ∃ M : ℂ → Coeff, PolyData M ∧ M 0 = rep j ∧
    ∀ᶠ t : ℂ in cofinite, Chart (M t) ∧ ∀ e, flags e (M t) = flags e (rep i)

theorem row_poly {p q a b c d} (hp : ScalarCurve p) (hq : ScalarCurve q)
    (ha : ScalarCurve a) (hb : ScalarCurve b) (hc : ScalarCurve c) (hd : ScalarCurve d) :
    PolyData (fun t ↦ row (p t) (q t) (a t) (b t) (c t) (d t)) :=
  ⟨hp,hq,ScalarCurve.const _,ha,hb,ScalarCurve.const _,hc,hd,ScalarCurve.const _⟩

set_option maxHeartbeats 800000 in
open ScalarCurve in
theorem families (i j) (h : j ∈ Fixed.f8_3.children i) : Family i j := by
  have hc : ∀ p q, q ∈ Fixed.f8_3.children p →
      p = 0 ∧ q = 1 ∨ p = 1 ∧ q = 2 ∨ p = 1 ∧ q = 3 ∨
      p = 2 ∧ q = 4 ∨ p = 2 ∧ q = 5 ∨ p = 3 ∧ q = 5 ∨
      p = 4 ∧ q = 6 ∨ p = 5 ∧ q = 6 ∨ p = 6 ∧ q = 7 ∨
      p = 7 ∧ q = 8 := by decide
  rcases hc i j h with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨fun t ↦ row 1 t 1 0 0 0,
      row_poly (const 1) param (const 1) (const 0) (const 0) (const 0),by simp [rep],?_⟩
    filter_upwards [good_param] with t ht
    simp [Chart,flags,Marked,Flat,rep,row,ht.1,ht.2,Ne.symm ht.1]
  · refine ⟨fun t ↦ row 1 0 t 0 1 0,
      row_poly (const 1) (const 0) param (const 0) (const 1) (const 0),by simp [rep],?_⟩
    filter_upwards [good_param] with t ht
    simp [Chart,flags,Marked,Flat,rep,row,ht.1,ht.2,Ne.symm ht.1]
  · refine ⟨fun t ↦ row t 0 1 0 0 0,
      row_poly param (const 0) (const 1) (const 0) (const 0) (const 0),by simp [rep],?_⟩
    filter_upwards [good_param] with t ht
    simp [Chart,flags,Marked,Flat,rep,row,ht.1,ht.2,Ne.symm ht.1]
  · refine ⟨fun t ↦ row 1 0 0 0 t 0,
      row_poly (const 1) (const 0) (const 0) (const 0) param (const 0),by simp [rep],?_⟩
    filter_upwards [good_param] with t ht
    simp [Chart,flags,Marked,Flat,rep,row,ht.1,ht.2,Ne.symm ht.1]
  · refine ⟨fun t ↦ row t 0 0 1 0 0,
      row_poly param (const 0) (const 0) (const 1) (const 0) (const 0),by simp [rep],?_⟩
    filter_upwards [good_param] with t ht
    simp [Chart,flags,Marked,Flat,rep,row,ht.1,ht.2,Ne.symm ht.1]
  · refine ⟨fun t ↦ row 0 0 t 1 0 0,
      row_poly (const 0) (const 0) param (const 1) (const 0) (const 0),by simp [rep],?_⟩
    filter_upwards [good_param] with t ht
    simp [Chart,flags,Marked,Flat,rep,row,ht.1,ht.2,Ne.symm ht.1]
  · refine ⟨fun t ↦ row (t^2) 0 0 (2*t) 1 0,
      row_poly (param.pow 2) (const 0) (const 0) ((const 2).mul param) (const 1) (const 0),by simp [rep],?_⟩
    filter_upwards [good_param] with t ht
    simp [Chart,flags,Marked,Flat,rep,row,ht.1,ht.2,Ne.symm ht.1,show (2*t)^2=4*t^2 by ring]
  · refine ⟨fun t ↦ row 0 0 0 t 1 0,
      row_poly (const 0) (const 0) (const 0) param (const 1) (const 0),by simp [rep],?_⟩
    filter_upwards [good_param] with t ht
    simp [Chart,flags,Marked,Flat,rep,row,ht.1,ht.2,Ne.symm ht.1]
  · refine ⟨fun t ↦ row 0 0 0 0 t 1,
      row_poly (const 0) (const 0) (const 0) (const 0) param (const 1),by simp [rep],?_⟩
    filter_upwards [good_param] with t ht
    simp [Chart,flags,Marked,Flat,rep,row,ht.1,ht.2,Ne.symm ht.1]
  · refine ⟨fun t ↦ row 0 0 0 0 0 t,
      row_poly (const 0) (const 0) (const 0) (const 0) (const 0) param,by simp [rep],?_⟩
    filter_upwards [good_param] with t ht
    simp [Chart,flags,Marked,Flat,rep,row,ht.1,ht.2,Ne.symm ht.1]

end FiniteHilbert.Eight
