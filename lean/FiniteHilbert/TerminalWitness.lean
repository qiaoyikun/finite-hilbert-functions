import FiniteHilbert.DiagonalTest
import FiniteHilbert.DiagonalPlanes
import FiniteHilbert.OmissionPlanes
import FiniteHilbert.FermatPlanes
import FiniteHilbert.TerminalArithmeticCases
import FiniteHilbert.TerminalNumerics

/-!
# A scalar linear stabilizer above the terminal threshold

Take the smaller side as the relation space. A Fermat relation
covers a line and all binary cases. Coded diagonal relations cover
2 ≤ r < n. The omission test covers n ≤ r.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H : HF} {r : ℕ}

variable (h : Shape H r)
include h

theorem Shape.witness (hr : r ≤ lastSize H) (hp : embDim H ^ 2 < r * lastSize H) :
    ∃ S : Submodule ℂ (W H), finrank ℂ S = r ∧ DiagonalTest h.degree S := by
  have h₁ : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
  have hn := two_letters h.letters_pos h.positive_last h₁ h.slots
  have hq : embDim H < lastSize H := by
    by_contra! hu
    exact hp.not_ge ((Nat.mul_le_mul (hr.trans hu) hu).trans_eq (sq _).symm)
  by_cases ha : embDim H = 2 ∨ r = 1
  · have hd : 3 ≤ lastDegree H := by
      by_contra! hl
      have he := h.slots
      rw [show lastDegree H = 2 from le_antisymm (by omega) h.degree] at he
      have hu := Rows.quad_twice (embDim H)
      rw [← he,mul_add,mul_one,← sq] at hu
      rcases ha with ha|ha
      · rw [ha] at hu
        norm_num at hu
        omega
      rw [ha,one_mul] at hp
      have hm : embDim H ≤ embDim H ^ 2 :=
        Nat.le_self_pow (by decide) _
      omega
    apply fermat_plane h.degree h.letters_pos hd h₁
    rw [h.size]
    rcases ha with ha|ha
    · rw [show embDim H ^ 2 = 4 by rw [ha]; decide]
      omega
    rw [ha,one_mul] at hp
    omega
  by_cases hsmall : r < embDim H
  · exact coded_plane h.degree (by omega) hsmall
  apply large_plane h.degree (by omega) (by omega)
  rw [h.size]
  omega

theorem Shape.witness_orbit (hr : r ≤ lastSize H) (hp : embDim H ^ 2 < r * lastSize H) :
    ∃ x : Classes H, embDim H ^ 2 - 1 ≤ fiberDimension x := by
  obtain ⟨S,hS,ht⟩ := h.witness hr hp
  apply DiagonalTest.exists_orbit h.degree (a := h.present S hS)
  rwa [h.plane_present]

end FiniteHilbert.Terminal
