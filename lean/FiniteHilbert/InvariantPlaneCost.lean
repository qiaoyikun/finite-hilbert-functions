import FiniteHilbert.FlagCost

/-!
# A two-stage count for planes invariant under a linear operator

First choose the image of W inside the range of A. Then choose W
between that image and its whole inverse image.
-/
noncomputable section
open HilbertModality Module
open FiniteHilbert.Parameters
namespace FiniteHilbert.Coordinates.Transport

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (C : Transport V ι)
variable {U W X : Submodule ℂ V}

variable (A : Module.End ℂ V)

theorem image_rank (W : Submodule ℂ V) :
    finrank ℂ (W.map A) + finrank ℂ (W ⊓ LinearMap.ker A : Submodule ℂ V) =
      finrank ℂ W := by
  have he := (A.comp W.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    ← W.finrank_map_subtype_eq,Submodule.map_comap_subtype] at he
  exact he

theorem preimage_rank (h : U ≤ LinearMap.range A) :
    finrank ℂ (U.comap A) = finrank ℂ U + finrank ℂ (LinearMap.ker A) := by
  have he : LinearMap.ker A ≤ U.comap A := by
    intro x hx
    rw [Submodule.mem_comap,LinearMap.mem_ker.mp hx]
    exact U.zero_mem
  rw [← image_rank A (U.comap A),Submodule.map_comap_eq,inf_eq_right.mpr h,inf_eq_right.mpr he]

def commutes (σ : ℂ ≃+* ℂ) := ∀ v, C.act σ (A v) = A (C.act σ v)

omit [FiniteDimensional ℂ V] in
theorem commutes.range {σ : ℂ ≃+* ℂ} (h : C.commutes A σ) :
    C.preserves σ (LinearMap.range A) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_,(h x).symm⟩

omit [FiniteDimensional ℂ V] in
theorem commutes.preimage {σ : ℂ ≃+* ℂ} (h : C.commutes A σ) (hu : C.preserves σ U) :
    C.preserves σ (U.comap A) := by
  intro x hx
  rw [Submodule.mem_comap,← h x]
  exact hu _ hx

theorem invariant_cost [Fintype ι] (hw : W.map A ≤ W) :
    let x := finrank ℂ (W.map A)
    let y := finrank ℂ (W ⊓ LinearMap.ker A : Submodule ℂ V)
    ∃ Z : Set ℂ, Z.Finite ∧
      Z.ncard ≤ x * (finrank ℂ (LinearMap.range A) - x) +
        y * (finrank ℂ (LinearMap.ker A) - y) ∧
      ∀ σ : ℂ ≃+* ℂ, C.commutes A σ → (∀ z ∈ Z, σ z = z) → C.preserves σ W := by
  have hr : W.map A ≤ LinearMap.range A := by
    rintro _ ⟨v,_,rfl⟩
    exact ⟨v,rfl⟩
  have hi : W ≤ (W.map A).comap A := fun x hx ↦ ⟨x,hx,rfl⟩
  obtain ⟨Z,hz,hc,hf⟩ := C.flag_cost bot_le hr
  obtain ⟨Y,hy,hd,hg⟩ := C.flag_cost hw hi
  refine ⟨Z ∪ Y,hz.union hy,?_,fun σ hs he ↦ ?_⟩
  · rw [finrank_bot,Nat.sub_zero] at hc
    have hx := image_rank A W
    rw [preimage_rank A hr,← hx,Nat.add_sub_cancel_left,Nat.add_sub_add_left] at hd
    exact (Set.ncard_union_le Z Y).trans (Nat.add_le_add hc hd)
  have h₀ : C.preserves σ (⊥ : Submodule ℂ V) := by
    intro v hv
    rw [Submodule.mem_bot] at hv
    rw [Submodule.mem_bot,hv]
    apply C.injective
    funext l
    rw [C.coord,map_zero,Pi.zero_apply,map_zero]
  have ha := hf σ h₀ (hs.range C A) (fun z hz' ↦ he z (.inl hz'))
  exact hg σ ha (hs.preimage C A ha) (fun y hy' ↦ he y (.inr hy'))

end FiniteHilbert.Coordinates.Transport
