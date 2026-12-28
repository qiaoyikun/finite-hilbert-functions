import FiniteHilbert.DualTopology
import FiniteHilbert.PencilOutputs

/-!
# The same pencil in dual coordinates

The two rows of an output map span the relation plane of its dual.
This also fixes the individual vertex labels.
-/

noncomputable section
open HilbertModality HilbertModality.Conics Module FiniteHilbert.SymSq
namespace FiniteHilbert.Pencils

variable {P : Pair} {A : Projection 3 2} {B : Projection 3 4}

theorem Outputs.perp_eq (h : Outputs A P) {u v : T} (hf : Forms u v P) :
    perp (LinearMap.ker A) = Submodule.span ℂ {u,v} := by
  have he : two.toLinearMap.comp A = (SymSq.polar 3 u).prod (SymSq.polar 3 v) := by
    apply squares_ext
    intro x
    obtain ⟨w,rfl⟩ := coords.symm.surjective x
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,h w,hf w]
    exact congrArg₂ Prod.mk (polar_square u _).symm (polar_square v _).symm
  have hk : LinearMap.ker A = perp (Submodule.span ℂ {u,v}) := by
    ext z
    rw [LinearMap.mem_ker,← two.map_eq_zero_iff,← LinearEquiv.coe_coe,
      ← LinearMap.comp_apply,he,LinearMap.prod_apply,mem_perp]
    change (SymSq.polar 3 u z,SymSq.polar 3 v z) = ((0,0) : ℂ × ℂ) ↔ _
    rw [Prod.mk.injEq,SymSq.polar_symm u,SymSq.polar_symm v]
    change _ ↔ Submodule.span ℂ {u,v} ≤ LinearMap.ker (SymSq.polar 3 z)
    rw [Submodule.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
    rfl
  rw [hk,perp_perp]

theorem Outputs.toRelations (h : Outputs A P)
    (he : LinearMap.ker B = perp (LinearMap.ker A)) {u v : T} (hf : Forms u v P) :
    Relations B P :=
  ⟨u,v,he.trans (h.perp_eq hf),hf⟩

end FiniteHilbert.Pencils
