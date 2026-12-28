import FiniteHilbert.ClassLayers
import FiniteHilbert.BoundarySaving

/-!
# A single matrix test for all large enough relation spaces

The test compares the parameters of the matrix to the codimension
of each of its eigenspaces on forms. The allowance b is zero for
a strict estimate and one for an exact modality estimate.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Presentation FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal

variable {H : HF} {r j b : ℕ}

def OperatorTest (H : HF) (j b : ℕ) : Prop :=
  ∀ (hd : 2 ≤ lastDegree H) (T : Flow.Square (embDim H)), ¬ Flow.Scalar T → ∀ t : ℂ,
    trSize ⊥ (Flow.entries T) + j * finrank ℂ ((Flow.induced hd T).eigenspace t) + j^2 ≤
      j * monomialCount (embDim H) (lastDegree H) + j + b

namespace Shape
variable (h : Shape H r)
include h

theorem off_positive {x : Classes H} (hx : x ∉ topLevel H) :
    0 < min r (lastSize H) := by
  have ht : fiberDimension x < maxFiber H := lt_of_le_of_ne (le_maxFiber x) hx
  have ht := ht.trans_le (h.maximum_le.trans (min_le_left _ _))
  have := h.positive_last
  by_contra! he
  rw [show r = 0 by omega,zero_mul] at ht
  omega

theorem test_bound (ht : OperatorTest H j b) (hj : j ≤ min r (lastSize H))
    (k : Subfield ℂ) {x : Classes H} (hx : fiberDimension x < embDim H ^ 2 - 1) :
    count k x + embDim H ^ 2 ≤ r * lastSize H + b := by
  obtain ⟨T,t,hn,hc⟩ := Flow.simultaneous h k hx
  have := hc j hj
  have := ht h.degree T hn t
  omega

theorem test_saving (ht : OperatorTest H j b) (hj : j ≤ min r (lastSize H)) :
    Saving H r b := fun k _ hx ↦ h.test_bound ht hj k hx

theorem test_strict (ht : OperatorTest H j 0) (hj : j ≤ min r (lastSize H))
    (k : Subfield ℂ) {x : Classes H} (hx : x ∉ topLevel H) :
    count k x < r * lastSize H + 1 - embDim H ^ 2 :=
  h.saving_boundary (h.test_saving ht hj) k hx

theorem test_upper (ht : OperatorTest H j b) (hj : j ≤ min r (lastSize H))
    (hb : b ≤ 1) (k : Subfield ℂ) (x : Classes H) :
    count k x + embDim H ^ 2 ≤ r * lastSize H + 1 :=
  h.saving_upper (h.test_saving ht hj) hb k x

theorem test_exact (ht : OperatorTest H j b) (hj : j ≤ min r (lastSize H))
    (hb : b ≤ 1) :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) :=
  h.saving_exact (h.test_saving ht hj) hb

theorem test_dense (ht : OperatorTest H j 0) (hj : j ≤ min r (lastSize H))
    (k : Subfield ℂ) (x : Classes H) :
    Dense (classOrbit k x) ↔ count k x = r * lastSize H + 1 - embDim H ^ 2 :=
  h.saving_dense (h.test_saving ht hj) k x

end Shape

end FiniteHilbert.Terminal
