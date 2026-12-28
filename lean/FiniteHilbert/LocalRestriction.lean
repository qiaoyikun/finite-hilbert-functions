import FiniteHilbert.MinorRestriction
import FiniteHilbert.LocalMinorTest

/-! Translate local tests to divisibility on the regular line. -/
noncomputable section
open Module Polynomial
namespace FiniteHilbert.SymSq.Minors

variable {F : Forms 2}

def evalLine : ℂ[X] →ₗ[ℂ] (ℂ → ℂ) where
  toFun p z := p.eval z
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [eval_smul]

theorem local_line {p : ℂ[X]} (h : evalLine p = restrictLine F) (t : ℂ) (r : ℕ) :
    F ∈ localSpace t 0 r ↔ (Polynomial.X - C t)^r ∣ p := by
  have he (z : ℂ) : eval z (p.comp (Polynomial.X + C t)) = F (point (t+z) (-1)) := by
    rw [eval_comp,eval_add,eval_X,eval_C,add_comm]
    exact congrFun h _
  rw [local_iff he,pow_zero,one_mul]
  constructor
  · rintro ⟨a,ha⟩
    have hb := congrArg (fun q : ℂ[X] ↦ q.comp (Polynomial.X - C t)) ha
    simp only [Polynomial.comp_assoc,Polynomial.add_comp,X_comp,C_comp,sub_add_cancel,comp_X,mul_comp,pow_comp] at hb
    exact ⟨_,hb⟩
  rintro ⟨a,rfl⟩
  rw [mul_comp,pow_comp,Polynomial.sub_comp,X_comp,C_comp,add_sub_cancel_right]
  exact dvd_mul_right _ _

end FiniteHilbert.SymSq.Minors
