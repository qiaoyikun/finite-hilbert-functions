import FiniteHilbert.TerminalForward
import FiniteHilbert.TerminalOrbits
import FiniteHilbert.PresentationClosure
import FiniteHilbert.Components
import FiniteHilbert.OrderCounts

/-!
# Perpendiculars preserve the topology and the specialization order
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Paired

variable {H K : HF} (h : Paired H K)

theorem continuous_opposite : Continuous h.opposite := by
  rw [continuous_def]
  intro U hU
  apply (open_iff_chart _).mpr
  intro u a ha
  obtain ⟨v,⟨c⟩⟩ := h.charts a
  obtain ⟨p,hp,hb⟩ := (open_iff_chart U).mp hU v (c.send a) ha
  obtain ⟨r,hr⟩ := PolyOn.eval (y := fun b ↦ chartCoords (c.send b)) c.forward p
  exact ⟨r,(hr a).symm.trans_ne hp,fun b hb' ↦ hb (c.send b) ((hr b).trans_ne hb')⟩

def homeomorph : Space H ≃ₜ Space K where
  toEquiv := h.presentations
  continuous_toFun := h.continuous_opposite
  continuous_invFun := h.flip.continuous_opposite

theorem image_closure (S : Set (Space H)) :
    h.opposite '' closure S = closure (h.opposite '' S) :=
  h.homeomorph.image_closure S

theorem image_fiber (a : Classes H) : h.opposite '' fiber a = fiber (h.dual a) := by
  ext x
  obtain ⟨b,rfl⟩ := h.presentations.surjective x
  exact (h.presentations.injective.mem_set_image).trans (h.fiber_iff a b).symm

theorem dual_le (a b : Classes H) : h.dual a ≤ h.dual b ↔ a ≤ b := by
  obtain ⟨x,rfl⟩ := classOf_surjective H a
  rw [dual_class,← mem_orbit_closure,← mem_orbit_closure,← h.image_fiber,← h.image_closure]
  exact h.presentations.injective.mem_set_image

def orderIso : Classes H ≃o Classes K where
  toEquiv := h.dualEquiv
  map_rel_iff' := h.dual_le _ _

theorem arrow_iff (a b : Classes H) : Arrow (h.dual a) (h.dual b) ↔ Arrow a b :=
  apply_covBy_apply_iff h.orderIso

theorem closed_iff (a : Classes H) : ClosedOrbit (h.dual a) ↔ ClosedOrbit a := by
  rw [closedOrbit_iff,closedOrbit_iff]
  exact h.orderIso.isMin_apply

end FiniteHilbert.Terminal.Paired
