import FiniteHilbert.MirrorWeight

/-!
# Disjoint letter kernels and a saturated pair
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

variable {n : ℕ} {T : Square n} {a : ℂ}

theorem mult_le (T : Square n) {a b : ℂ} (he : a ≠ b) :
    mult T a + mult T b ≤ n := by
  have := mult_rank T a
  have := mult_rank T b
  have := rank_sum T he
  omega

theorem mult_third (T : Square n) {a b c : ℂ} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hm : n ≤ mult T a + mult T b) :
    mult T c = 0 := by
  have he (x y : ℂ) (h : x ≠ y) :
      LinearMap.ker (letters T - (x/2) • 1) ≤ LinearMap.range (letters T - (y/2) • 1) :=
    distinct_images _ (by intro hw; exact h (by linear_combination 2*hw))
  have hn := mult_rank T b
  have ht := Submodule.eq_of_le_of_finrank_le (he a b hab)
    (show shiftRank T b ≤ mult T a by omega)
  have hc := he c b hbc.symm
  rw [← ht] at hc
  apply Submodule.finrank_eq_zero.mpr
  apply le_bot_iff.mp
  intro x hx
  have hh := hc hx
  rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,
    Module.End.one_apply,sub_eq_zero] at hh hx
  have hs : (a/2-c/2) • x = 0 := by rw [sub_smul,← hh,← hx,sub_self]
  exact (smul_eq_zero.mp hs).resolve_left (by
    intro h
    exact hac (by linear_combination 2*h))

end FiniteHilbert.Terminal.Quadrics
