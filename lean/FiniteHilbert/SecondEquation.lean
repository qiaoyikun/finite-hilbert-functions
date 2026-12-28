import FiniteHilbert.RankDrops

/-!
# A second-order symmetric equation and its recurrence along two chains
-/
noncomputable section
open Module FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Quadrics.Strings

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {P Q : Bilin V} {a b : ℂ} {x y : V}

structure System (A : Module.End ℂ V) (P Q : Bilin V) : Prop where
  swapP : ∀ x y, P x y = P y x
  swapQ : ∀ x y, Q x y = Q y x
  first : ∀ x y, P (A x) y + P x (A y) = Q x y
  second : ∀ x y, Q (A x) y + Q x (A y) = 0

def term (A : Module.End ℂ V) (a : ℂ) (x : V) (i : ℕ) := (factor A a ^ i) x

@[simp] theorem term_zero (A : Module.End ℂ V) (a : ℂ) (x : V) : term A a x 0 = x := rfl

theorem term_succ (A : Module.End ℂ V) (a : ℂ) (x : V) (i : ℕ) :
    term A a x (i+1) = factor A a (term A a x i) := by
  rw [term,pow_succ',Module.End.mul_apply]
  rfl

theorem term_shift (A : Module.End ℂ V) (a : ℂ) (x : V) (i : ℕ) :
    term A a (factor A a x) i = term A a x (i+1) := by
  rw [term,term,pow_succ,Module.End.mul_apply]

theorem term_end {m j : ℕ} (h : term A a x m = 0) (hj : m ≤ j) : term A a x j = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm,term,pow_add,Module.End.mul_apply,show (factor A a ^ m) x = 0 from h,map_zero]

variable (E : System A P Q)
include E

theorem System.shiftP (a b : ℂ) (x y : V) :
    P (factor A a x) y + P x (factor A b y) = Q x y - (a+b)*P x y := by
  simp only [factor_apply,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  linear_combination E.first x y

theorem System.shiftQ (a b : ℂ) (x y : V) :
    Q (factor A a x) y + Q x (factor A b y) = -(a+b)*Q x y := by
  simp only [factor_apply,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  linear_combination E.second x y

theorem System.oppositeP (h : a+b = 0) (x y : V) :
    P (factor A a x) y + P x (factor A b y) = Q x y := by
  simpa [h] using E.shiftP a b x y

theorem System.oppositeQ (h : a+b = 0) (x y : V) :
    Q (factor A a x) y = -Q x (factor A b y) :=
  eq_neg_of_add_eq_zero_left (by simpa [h] using E.shiftQ a b x y)

theorem System.boundary (h : a+b = 0) (hp : ∀ i, P (term A a x i) y = 0) (j : ℕ) :
    P x (term A b y (j+1)) = ((j:ℂ)+1)*Q x (term A b y j) := by
  induction j generalizing x with
  | zero =>
    have he := E.oppositeP h x y
    have ht : P (factor A a x) y = 0 := hp 1
    simpa [term_succ,ht] using he
  | succ j ih =>
    have hr : ∀ i, P (term A a (factor A a x) i) y = 0 := by
      intro i
      rw [term_shift,hp]
    have hi := ih hr
    rw [E.oppositeQ h,← term_succ] at hi
    rw [term_succ A b y (j+1),Nat.cast_succ]
    linear_combination E.oppositeP h x (term A b y (j+1)) - hi

theorem System.reflect_zero (h : a+b = 0) (i : ℕ) (x y : V) :
    Q (term A a x i) y = 0 ↔ Q x (term A b y i) = 0 := by
  induction i generalizing y with
  | zero => rfl
  | succ j ih =>
    rw [term_succ,E.oppositeQ h,neg_eq_zero,ih,term_shift]

theorem System.end_zero (h : a+b = 0) (hp : ∀ i, P (term A a x i) y = 0) (j : ℕ)
    (hy : P x (term A b y (j+1)) = 0) : Q (term A a x j) y = 0 := by
  rw [E.boundary h hp] at hy
  exact (E.reflect_zero h _ _ _).mpr ((mul_eq_zero.mp hy).resolve_left (by
    exact_mod_cast Nat.succ_ne_zero j))

theorem System.diagonal (hp : ∀ i, P (term A 0 x i) x = 0) (i : ℕ) :
    Q (term A 0 x i) x = 0 :=
  E.end_zero (add_zero 0) hp i ((E.swapP _ _).trans (hp _))

theorem System.unmatched (hne : a+b ≠ 0) {m n : ℕ}
    (hx : term A a x m = 0) (hy : term A b y n = 0) : P x y = 0 ∧ Q x y = 0 := by
  induction m generalizing x y n with
  | zero =>
    rw [term_zero] at hx
    simp [hx]
  | succ m ih =>
    rw [← term_shift] at hx
    induction n generalizing y with
    | zero =>
      rw [term_zero] at hy
      simp [hy]
    | succ n hj =>
      obtain ⟨h₁,h₂⟩ := ih hx hy
      rw [← term_shift] at hy
      obtain ⟨h₃,h₄⟩ := hj hy
      have hq : Q x y = 0 := by
        have he := E.shiftQ a b x y
        rw [h₂,h₄,add_zero] at he
        exact (mul_eq_zero.mp he.symm).resolve_left (neg_ne_zero.mpr hne)
      have hp := E.shiftP a b x y
      rw [h₁,h₃,add_zero,hq,zero_sub,eq_neg_iff_add_eq_zero,zero_add] at hp
      exact ⟨(mul_eq_zero.mp hp).resolve_left hne,hq⟩

end FiniteHilbert.Terminal.Quadrics.Strings
