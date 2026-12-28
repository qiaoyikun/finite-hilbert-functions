import FiniteHilbert.CyclicShiftRank
import FiniteHilbert.RowPolynomial
import FiniteHilbert.PackBlocks
import Mathlib.Algebra.Polynomial.RingDivision

/-! The quotient algebra contributes one block at every distinct root. -/
noncomputable section
open Module LinearMap Polynomial FiniteHilbert.Operator
namespace FiniteHilbert.Segre.Collision

variable {K : Type*} [Field K] {p d g : K[X]}
variable {t : K} {m j : ℕ}
open scoped Classical
variable {L : Blocks K}

theorem row_factor (L : Blocks K) (t : K) :
    ∃ q, rowPoly L id = (Polynomial.X - Polynomial.C t)^(total L t) * q ∧
      IsCoprime q (Polynomial.X - Polynomial.C t) := by
  induction L with
  | nil => exact ⟨1,by simp,isCoprime_one_left⟩
  | cons z L ih =>
    obtain ⟨a,m⟩ := z
    obtain ⟨q,hq,hc⟩ := ih
    rw [row_cons,hq,total_cons,id_eq]
    by_cases he : a = t
    · subst a
      exact ⟨q,by rw [if_pos rfl,pow_add,mul_assoc],hc⟩
    have h := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr he).isUnit
    exact ⟨_,by rw [if_neg he,zero_add,mul_left_comm],(h.pow_left (m := m)).mul_left hc⟩

theorem cyclic_record (hl : valid L) :
    Records (companionOp (rowPoly L id)) (pack L) := by
  have hp := row_monic L (id : K → K)
  refine ⟨pack_valid hl,?_,fun t j ↦ ?_⟩
  · rw [pack_size hl,← row_degree L (id : K → K)]
    exact (AdjoinRoot.powerBasis' hp).finrank.symm
  obtain ⟨q,he,hc⟩ := row_factor L t
  have ht : Thin (pack L) := thin_row ..
  rw [ht.profile_eq,pack_total,companion_nullity hp q he hc]

end FiniteHilbert.Segre.Collision
