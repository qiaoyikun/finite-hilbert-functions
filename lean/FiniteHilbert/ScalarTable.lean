import FiniteHilbert.WordBasis
import FiniteHilbert.StringCurves
import HilbertModality.Stretched

/-!
# Full binary growth followed by a scalar tail

Basis words are x through x^e and all mixed words of degree less than d,
including pure powers of y. In degree d a word with y-exponent q > 0 is
c(q) x^e. Higher words involving y are zero.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.ScalarTail

abbrev Mixed (d : ℕ) := Σ j : Fin (d-1), Fin (j.val+1)
abbrev Idx (e d : ℕ) := Fin e ⊕ Mixed d
abbrev Frame (e d m : ℕ) := Basis (Idx e d) ℂ (Vec m)
abbrev Coeff := ℕ → ℂ

variable {e d m p q r s : ℕ} (B : Frame e d m) (c : Coeff)

def P (p : ℕ) : Vec m := if h : 0 < p ∧ p ≤ e then B (.inl ⟨p-1,by omega⟩) else 0

def mixed (p q : ℕ) (hq : 0 < q) (h : p+q < d) : Mixed d :=
  ⟨⟨p+q-1,by omega⟩,⟨q-1,by dsimp; omega⟩⟩

def W (p q : ℕ) : Vec m :=
  if hq : 0 < q then
    if h : p+q < d then B (.inr (mixed p q hq h))
    else if p+q = d then c q • P B e else 0
  else P B p

def xp : Idx e d → ℕ
  | .inl i => i.val+1
  | .inr ⟨j,i⟩ => j.val-i.val

def yp : Idx e d → ℕ
  | .inl _ => 0
  | .inr ⟨_,i⟩ => i.val+1

def degree : Idx e d → ℕ
  | .inl i => i.val
  | .inr ⟨j,_⟩ => j.val

theorem degree_eq (i : Idx e d) : xp i + yp i = degree i + 1 := by
  rcases i with i | ⟨j,i⟩ <;> simp only [xp,yp,degree]
  omega

theorem pos (i : Idx e d) : 0 < xp i + yp i := by rw [degree_eq]; omega

theorem xp_mixed (hq : 0 < q) (h : p+q < d) :
    xp (.inr (mixed p q hq h) : Idx e d) = p := by simp only [xp,mixed]; omega

theorem yp_mixed (hq : 0 < q) (h : p+q < d) :
    yp (.inr (mixed p q hq h) : Idx e d) = q := by simp only [yp,mixed]; omega

theorem P_basis (i : Fin e) : P B (i.val+1) = B (.inl i) := by
  rw [P,dif_pos ⟨by omega,i.isLt⟩]; rfl

theorem P_stop (h : e < p) : P B p = 0 := dif_neg (by omega)

@[simp] theorem W_zero (p : ℕ) : W B c p 0 = P B p := by simp [W]

theorem W_mixed (hq : 0 < q) (h : p+q < d) :
    W B c p q = B (.inr (mixed p q hq h)) := by simp [W,hq,h]

theorem W_edge (hq : 0 < q) (h : p+q = d) : W B c p q = c q • P B e := by
  simp [W,hq,h]

theorem W_stop (hq : 0 < q) (h : d < p+q) : W B c p q = 0 := by
  simp [W,hq,h.not_ge,h.ne',h.not_gt,show ¬ p+q < d by omega]

theorem W_high (hd : d ≤ e) (h : e < p+q) : W B c p q = 0 := by
  by_cases hq : 0 < q
  · exact W_stop B c hq (hd.trans_lt h)
  rw [show q = 0 by omega,W_zero,P_stop B (by omega)]

theorem W_basis (i : Idx e d) : W B c (xp i) (yp i) = B i := by
  rcases i with i | ⟨j,i⟩
  · exact (W_zero B c _).trans (P_basis B i)
  simp only [xp,yp]
  rw [W_mixed B c (by omega) (by omega)]
  congr 2
  apply Sigma.ext
  · apply Fin.ext
    simp only [mixed]
    omega
  · apply (Fin.heq_ext_iff (by simp only [mixed]; omega)).mpr
    simp [mixed]

def law := Words.table B fun i j ↦ W B c (xp i+xp j) (yp i+yp j)

theorem law_basis (i j) : law B c (B i) (B j) = W B c (xp i+xp j) (yp i+yp j) :=
  Words.table_apply B _ _ _

theorem comm (x y : Vec m) : law B c x y = law B c y x := by
  apply Words.comm B _ x y
  intro i j
  rw [law_basis,law_basis,Nat.add_comm (xp i),Nat.add_comm (yp i)]

theorem shift (hd : 2 ≤ d) (he : d ≤ e) (f : Vec m →ₗ[ℂ] Vec m)
    (hrs : 0 < r+s) (hf : ∀ i, f (B i) = W B c (xp i+r) (yp i+s))
    (hpq : 0 < p+q) : f (W B c p q) = W B c (p+r) (q+s) := by
  have hp (n : ℕ) (hn : 0 < n) (hu : n ≤ e) : f (P B n) = W B c (n+r) s := by
    rw [P,dif_pos ⟨hn,hu⟩,hf,xp,yp,Nat.sub_add_cancel hn,Nat.zero_add]
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · rw [W_zero, Nat.zero_add]
    by_cases h : p ≤ e
    · exact hp p hpq h
    rw [P_stop B (by omega),map_zero,W_high B c he (by omega)]
  rcases lt_trichotomy (p+q) d with h|h|h
  · rw [W_mixed B c hq h,hf,xp_mixed,yp_mixed]
  · rw [W_edge B c hq h,map_smul,hp e (by omega) le_rfl,
      W_high B c he (by omega),smul_zero,W_stop B c (by omega) (by omega)]
  rw [W_stop B c hq h,map_zero,W_stop B c (by omega) (by omega)]

theorem mul (hd : 2 ≤ d) (he : d ≤ e) (hpq : 0 < p+q) (hrs : 0 < r+s) :
    law B c (W B c p q) (W B c r s) = W B c (p+r) (q+s) := by
  rw [comm]
  refine shift B c hd he _ hrs ?_ hpq
  intro i
  rw [comm,Nat.add_comm (xp i),Nat.add_comm (yp i)]
  apply shift B c hd he _ (pos i) _ hrs
  intro j
  rw [law_basis,Nat.add_comm (xp i),Nat.add_comm (yp i)]

theorem assoc (hd : 2 ≤ d) (he : d ≤ e) (x y z : Vec m) :
    law B c (law B c x y) z = law B c x (law B c y z) := by
  apply Words.assoc B _ x y z
  intro i j k
  have h := pos i
  have h' := pos j
  have h'' := pos k
  rw [law_basis,law_basis,← W_basis B c i,← W_basis B c k,
    mul B c hd he (by omega) h'',mul B c hd he h (by omega),
    Nat.add_assoc,Nat.add_assoc (yp i)]

theorem word_mem (he : d ≤ e) {t : ℕ} (h : t < p+q) :
    W B c p q ∈ Words.layer B degree t := by
  have hp {i : ℕ} (ht : t < i) : P B i ∈ Words.layer B degree t := by
    rcases le_or_gt i e with hu | hu
    · rw [P,dif_pos ⟨by omega,hu⟩]
      exact Words.word_mem _ _ _ (by simp only [degree]; omega)
    rw [P_stop B hu]
    exact Submodule.zero_mem _
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · rw [W_zero]; exact hp h
  rcases lt_trichotomy (p+q) d with hl|hl|hl
  · rw [W_mixed B c hq hl]
    exact Words.word_mem _ _ _ (by simp only [degree,mixed]; omega)
  · rw [W_edge B c hq hl]
    exact Submodule.smul_mem _ _ (hp (by omega))
  rw [W_stop B c hq hl]
  exact Submodule.zero_mem _

theorem reach (hd : 2 ≤ d) (he : d ≤ e) {t : ℕ} (h : t < p+q) :
    W B c p q ∈ powerFromOne (law B c) t := by
  induction t generalizing p q with
  | zero => exact Submodule.mem_top
  | succ t ih =>
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q =>
        have hh := law_mul_mem (W B c 0 1) (ih (by omega : t < 0+q))
        rw [mul B c hd he (by omega) (by omega), Nat.add_comm 1 q] at hh
        exact hh
    | succ p =>
      have hh := law_mul_mem (W B c 1 0) (ih (by omega : t < p+q))
      rw [mul B c hd he (by omega) (by omega),Nat.add_comm 1 p,Nat.zero_add] at hh
      exact hh

theorem powers (hd : 2 ≤ d) (he : d ≤ e) (t : ℕ) :
    powerFromOne (law B c) t = Words.layer B degree t := by
  apply Words.powers
  · intro i j
    rw [law_basis]
    exact word_mem B c he (by have := pos i; have := degree_eq j; omega)
  intro i t ht
  rw [← W_basis B c i]
  exact reach B c hd he (by rw [degree_eq]; omega)

theorem poly {f : ℂ → Coeff} (hf : ∀ i, ScalarCurve (fun t ↦ f t i)) :
    PolynomialCurve (fun t ↦ law B (f t)) := by
  apply curve_on_basis B
  intro i j
  simp only [law_basis, W]
  split
  · split
    · exact VecCurve.const _
    split
    · exact VecCurve.smul (hf _) (VecCurve.const _)
    exact VecCurve.const _
  exact VecCurve.const _

end FiniteHilbert.ScalarTail
