import FiniteHilbert.TerminalTranspose

/-!
# A single chart on the opposite side

The same quotient map on the common image works on the entire chart.
It also recovers each transposed projection from its new coordinates.
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Paired

variable {H K : HF} {u : Marks H} {v : Marks K}

/-- The image of every projection is spanned by the fixed marks v. -/
structure Charts (h : Paired H K) (u : Marks H) (v : Marks K) where
  q : QuotMap K
  normal (a : Entry u) : Normalized (h.opposite a.point) v (q.comp (h.projection a))
  fixed (a : Entry u) (i) : h.projection a (v i) = v i

variable {h : Paired H K}

def Charts.send (c : h.Charts u v) (a : Entry u) : Entry v :=
  ⟨h.opposite a.point,c.q.comp (h.projection a),c.normal a⟩

theorem Charts.recover (c : h.Charts u v) (a : Entry u) (x) :
    sectionMap v ((c.send a).q x) = h.projection a x := by
  have hz := (h.projection_zero a _).mpr
    (show residual (c.send a) x ∈ (h.opposite a.point).J from residual_mem (c.send a) x)
  rw [residual_apply,map_sub,section_apply,map_sum] at hz
  simp only [map_smul,c.fixed] at hz
  rw [section_apply]
  exact (sub_eq_zero.mp hz).symm

theorem charts (h : Paired H K) (a : Entry u) : ∃ v, Nonempty (h.Charts u v) := by
  obtain ⟨w,q,hq⟩ := has_chart (h.opposite a.point)
  have hk (x) : q x = 0 ↔ h.projection a x = 0 :=
    (hq.2 x).trans (h.projection_zero a x).symm
  have he (x) : q (h.projection a x) = q x := by
    rw [← sub_eq_zero,← map_sub,hk,map_sub,projection_mul,sub_self]
  refine ⟨fun i ↦ h.projection a (w i),⟨q,?_,fun b i ↦ h.projection_mul b a _⟩⟩
  intro b
  refine ⟨fun i ↦ ?_,fun z ↦ ?_⟩
  · rw [LinearMap.comp_apply,projection_mul,he,hq.1]
  rw [LinearMap.comp_apply,hk,projection_mul,projection_zero]

end FiniteHilbert.Terminal.Paired
