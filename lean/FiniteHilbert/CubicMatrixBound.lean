import FiniteHilbert.CubicTests
import FiniteHilbert.MatrixRankCost

/-!
# The matrix cost is absorbed by the cubic equation

For a nonscalar A in at least four variables every cubic eigenspace
has codimension at least the transcendence degree of the entries of A.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
open FiniteHilbert.Terminal.Flow FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Cubic

variable {H : HF} {n : ℕ} {t : ℂ}

variable {T : Square (embDim H)} (hd : lastDegree H = 3) (hn : 4 ≤ embDim H)
variable (hd' : 2 ≤ lastDegree H)
include hd hn

theorem cost (k : Subfield ℂ) (ht : ¬ Scalar T) (t : ℂ) :
    trSize k (Flow.entries T) + finrank ℂ ((induced hd' T).eigenspace t) ≤
      monomialCount (embDim H) 3 := by
  have he : finrank ℂ (Vec (embDim H)) = embDim H := by
    rw [Module.finrank_pi,Fintype.card_fin]
  have hb : trSize k (Flow.entries T) ≤ embDim H ^ 2 :=
    (trSize_le k (entries_finite T)).trans (entries_size T)
  by_cases hm : HasPlane (letters T) 2
  · by_cases hd6 : 6 ≤ embDim H
    · by_cases hm' : HasPlane (letters T) 3
      · exact (Nat.add_le_add_right hb _).trans (three_test hd hd6 hm' t)
      obtain ⟨a,ha⟩ := missing_plane (by omega) hm'
      rw [he] at ha
      have h₁ := eigenspace_cost k T a
      have h₂ := two_test (h := hd') hd hn hm t (a := a) (by omega) (.inr (by omega))
      omega
    by_cases hh : ∀ a, finrank ℂ ((letters T).eigenspace a) ≤ 1
    · exact (Nat.add_le_add_right hb _).trans (small_test hd hn (by omega) hh t)
    push_neg at hh
    obtain ⟨a,ha⟩ := hh
    have h₁ := eigenspace_cost k T a
    have h₂ := two_test (h := hd') hd hn hm t ha (.inl (by omega))
    omega
  obtain ⟨a,ha⟩ := missing_plane (by omega) hm
  rw [he] at ha
  have h₁ := eigenspace_cost k T a
  have h₂ := one_saving (h := finrank ℂ ((letters T).eigenspace a)) hn (by omega)
  have h₃ := eigenspace_bound hd' T ht t
  rw [(forms_size _ _).2,congrArg (monomialCount (embDim H)) hd,
    show lastDegree H - 1 = 2 by omega] at h₃
  omega

end FiniteHilbert.Terminal.Cubic
