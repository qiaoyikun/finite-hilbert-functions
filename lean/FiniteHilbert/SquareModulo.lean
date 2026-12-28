import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A square root of X modulo any polynomial prime to X, including repeated factors. -/
open Polynomial
namespace FiniteHilbert.Congruence

variable {K : Type*} [Field K] [IsAlgClosed K] [NeZero (2 : K)]

theorem correction {a s g h : K} (ha : a ≠ 0) (he : s^2 - a = g*h) :
    ∃ c : K, h + 2*c*s + c^2*g = 0 := by
  by_cases hg : g = 0
  · have hs : s ≠ 0 := by
      rintro rfl
      simp [hg,ha] at he
    refine ⟨-h/(2*s),?_⟩
    rw [hg,mul_zero,add_zero]
    field_simp
    ring
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  refine ⟨(b-s)/g,?_⟩
  field_simp
  linear_combination g^2 * hb - g^2 * he

theorem lift_root {a : K} (ha : a ≠ 0) {s g h : K[X]}
    (he : s^2 - X = g*h) : ∃ t : K[X], (X - C a)*g ∣ t^2 - X := by
  have hx := congrArg (eval a) he
  simp only [eval_sub,eval_pow,eval_X,eval_mul] at hx
  obtain ⟨c,hc⟩ := correction ha hx
  have hdiv : X - C a ∣ h + 2*C c*s + C c^2*g := by
    rw [dvd_iff_isRoot,IsRoot.def]
    simpa using hc
  obtain ⟨q,hq⟩ := hdiv
  refine ⟨s + C c*g,q,?_⟩
  calc
    _ = s^2 - X + g*(2*C c*s + C c^2*g) := by ring
    _ = g*(h + 2*C c*s + C c^2*g) := by rw [he]; ring
    _ = _ := by rw [hq]; ring

theorem square_mod (p : K[X]) (hp : p.eval 0 ≠ 0) :
    ∃ s : K[X], p ∣ s^2 - X := by
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hn : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hn,coeff_zero_eq_eval_zero]
      exact ⟨0,(IsUnit.map C (isUnit_iff_ne_zero.mpr hp)).dvd⟩
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root p
      (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)).ne'
    have ha' : a ≠ 0 := by rintro rfl; exact hp ha
    obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr ha
    subst p
    have hg' : g.eval 0 ≠ 0 := fun hz ↦ hp (by rw [eval_mul,hz,mul_zero])
    have hne : g ≠ 0 := by rintro rfl; exact hg' eval_zero
    rw [natDegree_mul (X_sub_C_ne_zero _) hne,natDegree_X_sub_C] at hd
    obtain ⟨s,h,he⟩ := ih g.natDegree (by omega) g hg' rfl
    exact lift_root ha' he

end FiniteHilbert.Congruence
