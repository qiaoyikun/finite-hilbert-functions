import FiniteHilbert.TernaryTable

/-! The powers and polynomial dependence of the seven-parameter family. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Twelve
open Spine

variable {e m p q r : ℕ} (B : BasisAt e m) (C : Pair)

def wt (a : Key e) := size a - 1

theorem W_mem (he : 4 ≤ e) {t : ℕ} (h : t < p+q+r) :
    W B C p q r ∈ Words.layer B wt t := by
  have hp {n : ℕ} (hn : t < n) : P B n ∈ Words.layer B wt t := by
    rcases le_or_gt n e with hu|hu
    · rw [P,dif_pos ⟨by omega,hu⟩]
      exact Words.word_mem _ _ _ (by simp only [wt,size,xp,yp,zp];omega)
    rw [P_stop B hu]
    exact Submodule.zero_mem _
  by_cases hm : 0 < q+r
  · rcases lt_trichotomy (p+q+r) 3 with hl|hl|hl
    · obtain ⟨hx,hy,hz⟩ := tag_ok (e := e) hm hl
      rw [W_low B C hm hl]
      exact Words.word_mem _ _ _ (by simp only [wt,size,hx,hy,hz];omega)
    · rw [W_edge B C hm hl]
      exact Submodule.smul_mem _ _ (hp (by omega))
    rw [W_stop B C hm hl]
    exact Submodule.zero_mem _
  rw [show q = 0 by omega,show r = 0 by omega,W_pure]
  exact hp (by omega)

theorem reach (he : 4 ≤ e) {t : ℕ} (h : t < p+q+r) :
    W B C p q r ∈ powerFromOne (law B C) t := by
  induction t generalizing p q r with
  | zero => exact Submodule.mem_top
  | succ t ih =>
    rcases p with _|p
    · rcases q with _|q
      · rcases r with _|r
        · omega
        have hh := law_mul_mem (W B C 0 0 1) (ih (by omega : t < 0+0+r))
        rw [mul B C he (by omega) (by omega),Nat.add_comm 1 r] at hh
        exact hh
      have hh := law_mul_mem (W B C 0 1 0) (ih (by omega : t < 0+q+r))
      rw [mul B C he (by omega) (by omega),Nat.add_comm 1 q,Nat.zero_add r] at hh
      exact hh
    have hh := law_mul_mem (W B C 1 0 0) (ih (by omega : t < p+q+r))
    rw [mul B C he (by omega) (by omega),Nat.add_comm 1 p,Nat.zero_add,Nat.zero_add] at hh
    exact hh

theorem powers (he : 4 ≤ e) (t : ℕ) :
    powerFromOne (law B C) t = Words.layer B wt t := by
  apply Words.powers
  · intro a b
    rw [law_basis]
    have h := pos a
    have h' := pos b
    unfold size at h h'
    exact W_mem B C he (by unfold wt size;omega)
  intro a t ht
  rw [← W_basis B C a]
  have ha := pos a
  unfold wt size at ht
  unfold size at ha
  exact reach B C he (by omega)

theorem tail (he : 4 ≤ e) : Tail B (law B C) 3 := by
  refine ⟨by decide,comm B C,?_,?_,?_⟩
  · intro i j hi hj
    simpa only [Nat.zero_add,W_pure] using mul B C he
      (show 0 < i+0+0 from hi) (show 0 < j+0+0 from hj)
  · intro i hi a
    rw [← W_pure B C i,← W_basis B C (.inr a),
      mul B C he (by omega) (pos _)]
    have h : 0 < yp (e := e) (.inr a) + zp (e := e) (.inr a) := by
      cases a <;> simp [yp,zp]
    exact W_stop B C (by omega) (by omega)
  rw [powers B C he, Words.layer,Submodule.span_le]
  rintro _ ⟨a|a,ha,rfl⟩
  · change 2 ≤ wt (e := e) (.inl a) at ha
    simp only [wt,size,xp,yp,zp] at ha
    exact Submodule.subset_span ⟨a.val+1,by change 3 ≤ a.val+1;omega,P_basis B a⟩
  change 2 ≤ wt (e := e) (.inr a) at ha
  cases a <;> simp [wt,size,xp,yp,zp] at ha

structure CoeffPoly {ι : Type} (φ : (ι → ℂ) → Prop) (D : ι → Pair) : Prop where
  a : φ (fun t ↦ (D t).a)
  b : φ (fun t ↦ (D t).b)
  c : φ (fun t ↦ (D t).c)
  d : φ (fun t ↦ (D t).d)
  u : φ (fun t ↦ (D t).u)
  v : φ (fun t ↦ (D t).v)
  w : φ (fun t ↦ (D t).w)

theorem poly {D : ℂ → Pair} (h : CoeffPoly ScalarCurve D) : PolynomialCurve (fun t ↦ law B (D t)) := by
  have hp (q r : ℕ) : ScalarCurve (fun t ↦ (D t).entry q r) := by
    unfold Pair.entry
    split
    · exact h.a
    · exact h.b
    · exact h.c
    · exact h.d
    · exact h.u
    · exact h.v
    · exact h.w
    exact ScalarCurve.const _
  apply curve_on_basis B
  intro a b
  simp only [law_basis,W]
  split
  · split
    · exact VecCurve.const _
    split
    · exact VecCurve.smul (hp _ _) (VecCurve.const _)
    exact VecCurve.const _
  exact VecCurve.const _

end FiniteHilbert.Twelve
