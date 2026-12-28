import FiniteHilbert.TerminalWitness
import FiniteHilbert.TerminalMaximal

/-!
# Exact largest orbit for all terminal functions

For n generators the maximum presentation-orbit dimension is
min(qr,n²-1). The equality uses both orientations of the test planes.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H : HF} {r : ℕ}
variable (h : Shape H r)
include h


theorem Shape.large_orbit (hp : embDim H ^ 2 < r * lastSize H) :
    ∃ a : Classes H, fiberDimension a = embDim H ^ 2 - 1 := by
  suffices ∃ x : Classes H, embDim H ^ 2 - 1 ≤ fiberDimension x by
    obtain ⟨x,hx⟩ := this
    exact ⟨x,le_antisymm (h.projective_bound x) hx⟩
  rcases le_total r (lastSize H) with hl|hl
  · exact h.witness_orbit hl hp
  let K := profile (embDim H) (lastDegree H) r
  have hr := h.positive_last.trans_le hl
  have hK : lastSize K = r := last_size _ _ _
  have P : Paired H K :=
    (congrArg (fun F ↦ Paired F K) h.profile_eq).mpr
      (paired h.letters_pos h.degree h.positive_last hr h.slots)
  have hb : embDim K ^ 2 < lastSize H * lastSize K := by
    rw [← P.letters,hK,mul_comm (lastSize H)]
    exact hp
  obtain ⟨x,hx⟩ := P.right.witness_orbit (hl.trans_eq hK.symm) hb
  exact ⟨P.flip.dual x,by rw [P.flip.fiber_eq,P.letters]; exact hx⟩

theorem Shape.peak :
    maxFiber H = min (r * lastSize H) (embDim H ^ 2 - 1) := by
  rcases le_or_gt (r * lastSize H) (embDim H ^ 2) with hp|hp
  · exact h.maximum_eq hp
  obtain ⟨a,ha⟩ := h.large_orbit hp
  exact le_antisymm h.maximum_le
    (min_le_of_right_le (ha.ge.trans (le_maxFiber a)))

theorem Shape.top_iff (a : Classes H) :
    a ∈ topLevel H ↔ fiberDimension a = min (r * lastSize H) (embDim H ^ 2 - 1) := by
  change fiberDimension a = maxFiber H ↔ _
  rw [h.peak]

theorem Shape.infinite_top (hp : embDim H ^ 2 ≤ r * lastSize H) :
    topLevel H = {a : Classes H |
      derivations a = embDim H * (radicalDim H - embDim H) + 1} := by
  ext a
  rw [Set.mem_setOf_eq,h.sharp_aut,h.top_iff,min_eq_right (by omega)]

end FiniteHilbert.Terminal
