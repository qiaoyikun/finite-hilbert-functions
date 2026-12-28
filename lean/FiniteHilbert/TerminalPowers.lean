import FiniteHilbert.TerminalPlanes
import FiniteHilbert.PowerPolarization
import HilbertModality.CubicHyperplane

/-!
# Powers of linear forms span the entire top layer
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module
namespace FiniteHilbert.Terminal

variable {H : HF}

def purePower (H : HF) (x : Vec (embDim H)) : W H :=
  ⟨lin H x ^ lastDegree H, Ideal.pow_mem_pow (lin_mem _) _⟩

theorem linear_generators (H : HF) : Ideal.span (Set.range (lin H)) = plusIdeal H := by
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨x,rfl⟩
    exact lin_mem _
  rw [plusIdeal_eq_span]
  refine Ideal.span_mono ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨_,lin_basis i⟩

set_option synthInstance.maxHeartbeats 80000 in
theorem power_span (H : HF) : Submodule.span ℂ (Set.range (purePower H)) = ⊤ := by
  let S := Submodule.span ℂ (Set.range (purePower H))
  have h : plusIdeal H ^ lastDegree H ≤ ofPlane S := by
    rw [← linear_generators,span_power]
    apply Ideal.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨purePower H x,Submodule.subset_span (Set.mem_range_self _),rfl⟩
  apply top_unique
  intro z _
  obtain ⟨v,hv,he⟩ := (show z.val ∈ S.map (W H).subtype from h z.property)
  exact (Subtype.ext he : v = z) ▸ hv

theorem power_ext {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {f g : W H →ₗ[ℂ] V} (h : ∀ x, f (purePower H x) = g (purePower H x)) : f = g := by
  apply LinearMap.ext
  intro z
  have hz : z ∈ Submodule.span ℂ (Set.range (purePower H)) := by rw [power_span]; trivial
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,rfl⟩ := hx
    exact h y
  | zero => simp
  | add x y _ _ hx hy => simp [hx,hy]
  | smul a x _ hx => simp [hx]

end FiniteHilbert.Terminal
