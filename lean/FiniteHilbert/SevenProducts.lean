import FiniteHilbert.SevenTable

/-! Multiplication by a word and associativity, including the extra cubic. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Seven
open Spine

variable {e m p q i j : ℕ} (B : BasisAt e m) (D : Data)

theorem R_pure (p : ℕ) : law B D (R B) (P B p) = 0 := by
  unfold P
  split
  · rw [law_R]
    simp [timesR,xp,yp]
  rw [map_zero]

theorem R_W : law B D (R B) (W B D p q) = timesR B D p q := by
  rcases Nat.eq_zero_or_pos q with rfl|h
  · simp [W_pure,R_pure,timesR]
  by_cases hl : p+q < 3
  · obtain ⟨hx,hy,_⟩ := tag_ok (e := e) h hl
    rw [W_low B D h hl,law_R,hx,hy]
  have hr : law B D (R B) (R B) = 0 := law_R _ _ _
  have hs : timesR B D p q = 0 := if_neg (by omega)
  rw [hs]
  rcases lt_trichotomy (p+q) 4 with ht|ht|ht
  · rw [W_three B D h (by omega)]
    simp [X,hr,R_pure]
  · rw [W_four B D h ht,map_smul,X,R_pure,smul_zero]
  rw [W_stop B D h ht,map_zero]

theorem shift (he : 5 ≤ e) (f : EndVec m) (hi : 0 < i+j)
    (hf : ∀ a : Key e, a ≠ .inr .r → f (B a) = W B D (xp a+i) (yp a+j))
    (hr : f (R B) = timesR B D i j) (hp : 0 < p+q) :
    f (W B D p q) = W B D (p+i) (q+j) := by
  have ht (n : ℕ) (hn : 0 < n) (hu : n ≤ e) : f (P B n) = W B D (n+i) j := by
    rw [P,dif_pos ⟨hn,hu⟩,hf _ (by simp),xp,yp,Nat.sub_add_cancel hn,Nat.zero_add]
  have hx : f (X B) = 0 := (ht e (by omega) le_rfl).trans (W_high B D he (by omega))
  rcases Nat.eq_zero_or_pos q with rfl|h
  · rw [W_pure,Nat.zero_add]
    by_cases hu : p ≤ e
    · exact ht p (by omega) hu
    rw [P_stop B (by omega),map_zero,W_high B D he (by omega)]
  rcases lt_trichotomy (p+q) 3 with hl|hl|hl
  · obtain ⟨hx,hy,hn⟩ := tag_ok (e := e) h hl
    rw [W_low B D h hl,hf _ (by simpa),hx,hy]
  · rw [W_three B D h hl,map_add,map_add,map_smul,map_smul,map_smul,hr,hx,smul_zero,add_zero,
      ht _ (by omega) (by omega)]
    rcases (by omega : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 ∨ 2 ≤ i+j) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|hu
    · rw [W_kill B D (by omega) (by omega),W_four B D (by omega) (by omega)]
      simp [timesR,smul_smul]
    · rw [W_pure,Nat.sub_add_cancel (by omega : 1 ≤ e),W_four B D (by omega) (by omega)]
      simp [timesR,X]
    rw [W_high B D he (by omega),W_stop B D (by omega) (by omega),
      timesR,if_neg (by omega),smul_zero,smul_zero,add_zero]
  rw [W_stop B D (by omega : 0 < q+j) (by omega)]
  rcases eq_or_lt_of_le (show 4 ≤ p+q from hl) with ht|ht
  · rw [W_four _ _ h ht.symm,map_smul,hx,smul_zero]
  rw [W_stop B D h ht,map_zero]

theorem mul_basis (he : 5 ≤ e) (hp : 0 < p+q) (a : Key e) (ha : a ≠ .inr .r) :
    law B D (W B D p q) (B a) = W B D (p+xp a) (q+yp a) := by
  rw [comm]
  refine shift B D he _ (pos a) ?_ ?_ hp
  · intro b hb
    rw [law_basis _ _ ha hb,Nat.add_comm (xp a),Nat.add_comm (yp a)]
  rw [comm,law_R]

theorem mul (he : 5 ≤ e) (hp : 0 < p+q) (hi : 0 < i+j) :
    law B D (W B D p q) (W B D i j) = W B D (p+i) (q+j) := by
  rw [comm]
  refine shift B D he _ hi ?_ ?_ hp
  · intro a ha
    rw [mul_basis _ _ he hi _ ha,Nat.add_comm i,Nat.add_comm j]
  rw [comm,R_W]

theorem X_mul (he : 5 ≤ e) (x : Vec m) : law B D (X B) x = 0 := by
  have ht : law B D (X B) = 0 := by
    apply B.ext
    intro i
    by_cases hi : i = .inr .r
    · subst i;rw [comm];exact R_pure _ _ _
    have hp := pos i
    unfold size at hp
    rw [X,← W_pure B D,mul_basis B D he (by omega) i hi,W_high B D he (by omega)]
    rfl
  rw [ht,LinearMap.zero_apply]

theorem R_left (he : 5 ≤ e) (i j : Key e) :
    law B D (law B D (R B) (B i)) (B j) = 0 := by
  rw [law_R,timesR]
  split
  · rw [map_smul,LinearMap.smul_apply,X_mul _ _ he,smul_zero]
  rw [map_zero,LinearMap.zero_apply]

theorem R_right (he : 5 ≤ e) (i j : Key e) :
    law B D (R B) (law B D (B i) (B j)) = 0 := by
  by_cases hi : i = .inr .r
  · subst i;rw [comm];exact R_left B D he j _
  by_cases hj : j = .inr .r
  · subst j;rw [comm,comm B D (B i)];exact R_left B D he i _
  have h := pos i
  have h' := pos j
  unfold size at h h'
  rw [law_basis B D hi hj,R_W,timesR,if_neg (by omega)]

theorem assoc (he : 5 ≤ e) (x y z) :
    law B D (law B D x y) z = law B D x (law B D y z) := by
  apply Words.assoc B _ x y z
  intro a b c
  by_cases ha : a = .inr .r
  · subst a
    exact (R_left B D he _ _).trans (R_right B D he _ _).symm
  by_cases hb : b = .inr .r
  · subst b
    rw [comm B D (B a),comm B D (B a)]
    exact (R_left B D he _ _).trans (R_left B D he _ _).symm
  by_cases hc : c = .inr .r
  · subst c
    rw [comm B D (law B D _ _),comm B D (B b),comm B D (B a) (law B D _ _)]
    exact (R_right B D he _ _).trans (R_left B D he _ _).symm
  have hi := pos a
  have hj := pos b
  unfold size at hi hj
  rw [comm B D (B a) (law B D _ _),law_basis _ _ ha hb,law_basis _ _ hb hc,
    mul_basis B D he (by omega) c hc,mul_basis B D he (by omega) a ha]
  simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

end FiniteHilbert.Seven
