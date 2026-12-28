import FiniteHilbert.MarkedOrder
import FiniteHilbert.MarkedChoices

/-! Forgetting the mark preserves strict comparisons and dimension drops. -/
noncomputable section
open HilbertModality hiding X
open Polynomial
namespace FiniteHilbert.BinaryForms.Marked

variable {d n e r l j : ℕ} {u : Vec r} {v : Vec d} {a : ℂ}

open FiniteHilbert.LongScalar
variable {H : HF} (D : Diagram H d) (he : n+2 < e)

variable (hn : n < d) {x y : Punctured he}

open FiniteHilbert.Presentation

theorem dimension (x : Punctured he) :
    fiberDimension x.val = e-(n+2)+1 + fiberDimension (forget D he hn x) := by
  rcases strata (lower n) he x.val with ho|h|⟨j,hj,hl,h⟩|⟨r,u,hr,hu,h⟩
  · exact (x.property ho).elim
  · rw [forget_constant D he hn h,Diagram.one,D.dim,pure_count (by omega),h,
      dim_constant (lower n) he]
    omega
  · rw [forget_power D he hn hj hl h,Diagram.twoPoint,D.dim,
      pair_count (valid_smaller hj (hl.trans_lt hn)),h,dim_mono (lower n) he hj hl]
    omega
  obtain ⟨v,hv,hc,_⟩ := project_of_eq D he hn h hr
  have hp := positive hu
  have hh := distinct_pos hp u
  have ht := mt (BinaryForms.constant_iff hp).mpr hu
  rw [hv,D.dim,h,dim_many (lower n) he hr hu]
  omega

theorem strict : StrictMono (forget D he hn) := by
  intro x y h
  refine lt_of_le_of_ne (monotone D he hn h.le) fun e ↦ ?_
  have heq := dimension D he hn x
  rw [e,← dimension D he hn y] at heq
  exact (fiberDimension_strictMono _ (show x.val < y.val from h)).ne heq

end FiniteHilbert.BinaryForms.Marked
