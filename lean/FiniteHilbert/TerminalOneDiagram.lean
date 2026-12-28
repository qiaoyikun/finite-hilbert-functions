import FiniteHilbert.TerminalOneTopology
import FiniteHilbert.CofiniteDiagram

/-!
# The finite remainder and the common lower set in terminal modality one
-/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Parameters
open FiniteHilbert.CofiniteDiagram
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) (hp : r * lastSize H = embDim H ^ 2)
variable {S : Set (Classes H)}
include h hp

theorem finite_exceptional : (exceptional (Classes H)).Finite := by
  apply finite_exceptions (h.smaller_finite hp)
  · exact fun _ ha ↦ topLevel_maximal (not_not.mp ha)
  exact fun b ↦ h.one_constructible hp (Moduli.constructible_above b)

theorem finite_common : (CofiniteDiagram.common (Classes H)).Finite :=
  (h.finite_exceptional hp).subset (common_subset _)

theorem open_typical : IsOpen (typical (Classes H)) := by
  rw [← isClosed_compl_iff,h.one_closed hp]
  exact .inr ⟨h.finite_exceptional hp,exceptional_lower _⟩

theorem typical_card : Nonempty (↥(typical (Classes H)) ≃ ℂ) := by
  letI : Infinite (Classes H) := not_finite_iff_infinite.mp (fun hf ↦ hp.not_lt
    (h.finite_iff.mp hf))
  have hi := (h.finite_exceptional hp).infinite_compl
  have hc := (Moduli.constructible_classes H).diff
    (Moduli.constructible_closed (h.open_typical hp).isClosed_compl)
  simp only [exceptional,compl_compl] at hi
  simp at hc
  exact hc.continuum hi

theorem one_order_continuous {K : HF} {s : ℕ} (g : Shape K s)
    (hg : s * lastSize K = embDim K ^ 2) (e : Classes H ≃o Classes K) :
    Continuous e := by
  rw [continuous_iff_isClosed]
  intro T hT
  rw [g.one_closed hg] at hT
  rw [h.one_closed hp]
  rcases hT with rfl|⟨hf,hl⟩
  · exact .inl Set.preimage_univ
  exact .inr ⟨hf.preimage e.injective.injOn,fun _ _ h h' ↦ hl (e.monotone h) h'⟩

def one_homeomorph {K : HF} {s : ℕ} (g : Shape K s)
    (hg : s * lastSize K = embDim K ^ 2) (e : Classes H ≃o Classes K) :
    Classes H ≃ₜ Classes K where
  toEquiv := e.toEquiv
  continuous_toFun := h.one_order_continuous hp g hg e
  continuous_invFun := g.one_order_continuous hg h hp e.symm

end FiniteHilbert.Terminal.Shape
