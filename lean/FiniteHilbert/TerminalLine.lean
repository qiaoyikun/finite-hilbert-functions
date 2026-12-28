import FiniteHilbert.TerminalOrbits

/-!
# A presentation with one relation in its last degree
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} (h : Shape H 1)

def line {z : W H} (hz : z ≠ 0) : Space H :=
  h.present (Submodule.span ℂ {z}) (finrank_span_singleton hz)

@[simp] theorem plane_line {z : W H} (hz : z ≠ 0) :
    plane (h.line hz) = Submodule.span ℂ {z} :=
  h.plane_present _ _

theorem line_of_mem {a : Space H} {z : W H} (hz : z ≠ 0) (ha : z ∈ plane a) :
    h.line hz = a := by
  apply h.plane_injective
  rw [plane_line]
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).mpr ha) ?_
  intro w hw
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨z,ha⟩ : plane a)
    (fun he ↦ hz (congrArg Subtype.val he))).mp (h.plane_dim a) ⟨w,hw⟩
  exact Submodule.mem_span_singleton.mpr ⟨c,congrArg Subtype.val hc⟩

theorem exists_line (a : Space H) : ∃ (z : W H) (hz : z ≠ 0), h.line hz = a := by
  have hn : plane a ≠ ⊥ := by
    intro he
    have hd := h.plane_dim a
    rw [he,finrank_bot] at hd
    exact zero_ne_one hd
  obtain ⟨z,ha,hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨z,hz,h.line_of_mem hz ha⟩

def point {z : W H} (hz : z ≠ 0) : Classes H := classOf (h.line hz)

theorem point_iff {z w : W H} (hz : z ≠ 0) (hw : w ≠ 0) :
    h.point hz = h.point hw ↔ ∃ (f : Move H) (c : ℂ), c ≠ 0 ∧ action f z = c • w := by
  rw [point,point,h.orbit_iff,plane_line,plane_line]
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
      ((hf z).mp (Submodule.mem_span_singleton_self z))
    refine ⟨f,c,fun he ↦ hz ((action f).map_eq_zero_iff.mp ?_),hc.symm⟩
    rw [← hc,he,zero_smul]
  rintro ⟨f,c,hc,he⟩
  refine ⟨f,fun x ↦ ?_⟩
  rw [← Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc) w,← he]
  simp only [Submodule.mem_span_singleton]
  refine exists_congr fun a ↦ ?_
  rw [← (action f).map_smul a z,(action f).injective.eq_iff]

end FiniteHilbert.Terminal.Shape
