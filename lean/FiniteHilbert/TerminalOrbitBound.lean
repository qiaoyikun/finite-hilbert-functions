import FiniteHilbert.NormalizedParameters
import FiniteHilbert.PolynomialQuotients
import FiniteHilbert.ProjectiveCoordinates
import FiniteHilbert.TerminalPullback
import FiniteHilbert.TerminalSize
import FiniteHilbert.TerminalDimension

/-!
# The projective bound on every terminal presentation orbit

One normalized matrix of size n suffices per presentation. This
bounds every chart independently of the size of the last piece.
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} {u : Marks H} (h : Shape H r)

include h

theorem orbit_chart_bound (x : Classes H) (u : Marks H) :
    affineDim (chart H (Space.J '' fiber x) u) ≤ natDim (embDim H ^ 2 - 1) := by
  obtain ⟨a,rfl⟩ := classOf_surjective H x
  obtain ⟨v,q,hv⟩ := has_chart a
  obtain ⟨d,hd⟩ := exists_frame a.mem hv.1 hv.2
  obtain ⟨L,_,hk⟩ := exists_chart_frame a.mem hv.1 hv.2 d hd
  let Ω := {b : Entry u // b.point ∈ fiber (classOf a)}
  choose f g hf hi he using fun b : Ω ↦
    h.projective_move (a := a) (b := b.val.point) b.property
  let M (b : Ω) := L.comp (prolong (action (f b)).toLinearMap)
  have hm (b : Ω) (z) : wide H (M b) z = 0 ↔ z ∈ b.val.point.J :=
    h.pullback_kernel (T := (action (f b)).toLinearMap) (he b) hk z
  have hp (z j) : PolyOn (entries ∘ g) (fun b ↦ M b z j) :=
    polynomial_extension hf ((LinearMap.proj j).comp L) z
  rw [Paired.chart_range]
  refine (chart_parameters (fun b : Ω ↦ b.val) M hm hp).trans ?_
  simpa only [MatrixIndex,Fintype.card_prod,Fintype.card_fin,sq] using
    normalized_parameters (x := entries ∘ g) hi

theorem projective_bound (x : Classes H) :
    fiberDimension x ≤ embDim H ^ 2 - 1 := by
  apply natDim_le_natDim.mp
  rw [← fiberDimension_spec]
  exact iSup_le (h.orbit_chart_bound x)

theorem min_bound (x : Classes H) :
    fiberDimension x ≤ min (r * lastSize H) (embDim H ^ 2 - 1) :=
  le_min (h.orbit_bound x) (h.projective_bound x)

end FiniteHilbert.Terminal.Shape
