import FiniteHilbert.InvariantPlaneCost

/-!
# Lifting an invariant image inside a prescribed ambient subspace

If W ≤ X and A W ≤ W, then W lies between A W and
X ∩ A⁻¹(A W). The difference of the endpoint dimensions is
precisely the dimension lost on X.
-/
noncomputable section
open HilbertModality Module
open FiniteHilbert.Parameters
namespace FiniteHilbert.Coordinates.Transport

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (C : Transport V ι)
variable {U W X : Submodule ℂ V}


variable (A : Module.End ℂ V)

theorem relative_rank (h : U ≤ X.map A) :
    finrank ℂ (X ⊓ U.comap A : Submodule ℂ V) =
      finrank ℂ U + finrank ℂ (X ⊓ LinearMap.ker A : Submodule ℂ V) := by
  have he : (X ⊓ U.comap A).map A = U := by
    apply le_antisymm (Submodule.map_le_iff_le_comap.mpr inf_le_right)
    intro v hv
    obtain ⟨w,hw,rfl⟩ := h hv
    exact ⟨w,⟨hw,hv⟩,rfl⟩
  have hi : LinearMap.ker A ≤ U.comap A := by
    intro v hv
    rw [Submodule.mem_comap,LinearMap.mem_ker.mp hv]
    exact U.zero_mem
  have hr := image_rank A (X ⊓ U.comap A)
  rwa [he,inf_assoc,inf_eq_right.mpr hi,eq_comm] at hr

theorem lift_cost [Fintype ι] (hx : W ≤ X) (hw : W.map A ≤ W) :
    let a := finrank ℂ (W ⊓ LinearMap.ker A : Submodule ℂ V)
    let b := finrank ℂ (X ⊓ LinearMap.ker A : Submodule ℂ V) - a
    ∃ Z : Set ℂ, Z.Finite ∧ Z.ncard ≤ a*b ∧
      ∀ σ : ℂ ≃+* ℂ, C.commutes A σ → C.preserves σ X → C.preserves σ (W.map A) →
        (∀ z ∈ Z, σ z = z) → C.preserves σ W := by
  have hi : W ≤ X ⊓ (W.map A).comap A :=
    le_inf hx (fun x h ↦ ⟨x,h,rfl⟩)
  obtain ⟨Z,hz,hc,hf⟩ := C.flag_cost hw hi
  refine ⟨Z,hz,?_,fun σ hs hp he ↦ hf σ he ?_⟩
  · rw [relative_rank A (Submodule.map_mono hx),← image_rank A W,
      Nat.add_sub_cancel_left,Nat.add_sub_add_left] at hc
    exact hc
  exact fun v hv ↦ ⟨hp v hv.1,hs.preimage C A he v hv.2⟩

end FiniteHilbert.Coordinates.Transport
