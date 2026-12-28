import FiniteHilbert.TerminalIdeals
import FiniteHilbert.PresentationSpace

/-!
# From an arbitrary terminal plane to its presentation and back
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H : HF} {r : ℕ}

set_option synthInstance.maxHeartbeats 80000 in
theorem kill {x y : Trunc H} (hx : x ∈ plusIdeal H) (hy : y ∈ W H) : x*y = 0 := by
  have h : x*y ∈ plusIdeal H ^ (lastDegree H + 1) := by
    rw [pow_succ']
    exact Ideal.mul_mem_mul hx hy
  rwa [plusIdeal_nilpotent,Ideal.mem_bot] at h

def ofPlane (S : Submodule ℂ (W H)) : Ideal (Trunc H) where
  __ := (S.map (W H).subtype).toAddSubmonoid
  smul_mem' := by
    intro x y hy
    change x*y ∈ S.map (W H).subtype
    obtain ⟨z,hz,rfl⟩ := (show y ∈ S.map (W H).subtype from hy)
    obtain ⟨c,hc⟩ := sub_scalar_mem_plusIdeal H x
    have he := kill hc z.property
    rw [sub_mul,sub_eq_zero,← Algebra.smul_def] at he
    exact ⟨c • z,S.smul_mem _ hz,he.symm⟩

def plane (a : Space H) : Submodule ℂ (W H) := (plain a.J).comap (W H).subtype

theorem plane_mem (a : Space H) (x : W H) : x ∈ plane a ↔ x.val ∈ a.J := Iff.rfl

theorem Shape.map_plane (h : Shape H r) (a : Space H) :
    (plane a).map (W H).subtype = plain a.J := by
  rw [plane,Submodule.map_comap_subtype,inf_eq_right.mpr (h.subspace a.mem).1]

theorem Shape.plane_dim (h : Shape H r) (a : Space H) :
    finrank ℂ (plane a) = r := by
  rw [(Submodule.equivMapOfInjective _ (W H).subtype_injective (plane a)).finrank_eq,
    h.map_plane]
  exact (h.subspace a.mem).2

theorem Shape.plane_injective (h : Shape H r) : Function.Injective (plane (H := H)) := by
  intro a b he
  have hj : plain a.J = plain b.J := by rw [← h.map_plane,← h.map_plane,he]
  exact Space.ext (Ideal.ext fun x ↦ SetLike.ext_iff.mp hj x)

def Shape.present (h : Shape H r) (S : Submodule ℂ (W H)) (hs : finrank ℂ S = r) :
    Space H := by
  refine ⟨ofPlane S,h.mem ?_ ?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  change finrank ℂ (S.map (W H).subtype) = r
  rw [← (Submodule.equivMapOfInjective _ (W H).subtype_injective S).finrank_eq,hs]

@[simp] theorem Shape.plane_present (h : Shape H r) (S : Submodule ℂ (W H))
    (hs : finrank ℂ S = r) : plane (h.present S hs) = S :=
  Submodule.comap_map_eq_of_injective (W H).subtype_injective _

def Shape.planes (h : Shape H r) : Space H ≃ {S : Submodule ℂ (W H) // finrank ℂ S = r} :=
  ⟨fun a ↦ ⟨plane a,h.plane_dim a⟩,fun S ↦ h.present S.val S.property,
    fun a ↦ h.plane_injective (h.plane_present (plane a) _),
    fun S ↦ Subtype.ext (h.plane_present S.val _)⟩

end FiniteHilbert.Terminal
