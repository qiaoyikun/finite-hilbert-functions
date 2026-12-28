import FiniteHilbert.SupportBasis

/-!
# Two consecutive noncentral weights and their reflections would need five letters
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

variable {n : ℕ} {T : Square n} {a : ℂ}

theorem five_mirrors (T : Square n) (hn : n = 4) {t s : ℂ} (hs : s ≠ t)
    (hr : Reflects T t) (ht : 0 < mult T t) (ha : 0 < mult T s) :
    mult T (2*s-t) = 0 := by
  by_contra! hh
  have hb := Nat.pos_of_ne_zero hh
  let f : Fin 5 → ℂ := fun i ↦ (i.val : ℂ)*(s-t)+(3*t-2*s)
  have hi : Function.Injective f := by
    intro i j he
    have e : (i.val : ℂ) = (j.val : ℂ) :=
      mul_right_cancel₀ (sub_ne_zero.mpr hs) (add_right_cancel he)
    exact Fin.ext (by exact_mod_cast e)
  have hl : Set.range f ⊆ support T := by
    rintro _ ⟨i,rfl⟩
    change 0 < mult T (f i)
    fin_cases i
    · change 0 < mult T (f 0)
      rw [show f 0 = 2*t-(2*s-t) by norm_num [f]; ring]
      exact hr _ hb
    · change 0 < mult T (f 1)
      rw [show f 1 = 2*t-s by norm_num [f]; ring]
      exact hr _ ha
    · change 0 < mult T (f 2)
      rw [show f 2 = t by norm_num [f]; ring]
      exact ht
    · change 0 < mult T (f 3)
      rw [show f 3 = s by norm_num [f]; ring]
      exact ha
    change 0 < mult T (f 4)
    rw [show f 4 = 2*s-t by norm_num [f]; ring]
    exact hb
  have he := (Set.ncard_le_ncard hl (finite_weights T)).trans (support_size T)
  rw [← Set.Nat.card_coe_set_eq,← Nat.card_congr (Equiv.ofInjective f hi),Nat.card_fin] at he
  omega

end FiniteHilbert.Terminal.Quadrics
