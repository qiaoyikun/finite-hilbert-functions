import FiniteHilbert.FiveMinorSmall
import FiniteHilbert.FiveMinorFour
import FiniteHilbert.FiveMinorTop
import FiniteHilbert.MinorAlignment

/-! Each size admits its own projective identification, even for the full minor spaces. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors Matrix
namespace FiniteHilbert.Segre.Five.MinorExample

def exchange := LinearEquiv.funCongrLeft ℂ ℂ (Equiv.swap (0 : Fin 2) 1)

theorem exchange_mon : change exchange (mon 5 2) = mon 5 3 := by
  apply form_ext
  intro x y
  rw [change_apply,mon_point]
  have h : (point x y).comp exchange.toLinearMap = point y x := by
    apply LinearMap.ext
    intro v
    change x * v 1 + y * v 0 = y * v 0 + x * v 1
    rw [add_comm]
  rw [h,mon_point,mul_comm]

theorem equal_below (k : ℕ) (h : k ≠ 5) : system (pair false) k = system (pair true) k := by
  by_cases h₀ : k = 0
  · subst k; exact empty_size _ _
  by_cases h₄ : k = 4
  · subst k; rw [four,four]
  by_cases h₅ : 5 < k
  · rw [too_large h₅,too_large h₅]
  rw [lower _ _ (by omega) (by omega),lower _ _ (by omega) (by omega)]

theorem separate (k : ℕ) : Minors.Projective (pair false) (pair true) k := by
  by_cases h : k = 5
  · subst k
    refine ⟨exchange,?_⟩
    rw [left_line,right_line,Submodule.map_span,Set.image_singleton,
      LinearEquiv.coe_coe,exchange_mon]
  exact projective_eq (equal_below k h)

end FiniteHilbert.Segre.Five.MinorExample
