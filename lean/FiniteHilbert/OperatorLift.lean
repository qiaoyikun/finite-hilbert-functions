import FiniteHilbert.PreservedBasis
import FiniteHilbert.OperatorField

/-!
# Reconstructing an operator after passing to a shifted image

Suppose R = (A-a)W has dimension r and codimension h in W.
The image uses at most rh parameters. Once A is known on R, the
values of A-a on h additional generators use at most another rh.
-/
noncomputable section
open HilbertModality Module
open FiniteHilbert.Parameters
namespace FiniteHilbert.Coordinates.Transport

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (C : Transport V ι)
variable {U W X : Submodule ℂ V}

variable {A : Module.End ℂ V} {a : ℂ}

def onPlane (σ : ℂ ≃+* ℂ) (A : Module.End ℂ V) (W : Submodule ℂ V) : Prop :=
  ∀ x ∈ W, C.act σ (A x) = A (C.act σ x)

def records (A : Module.End ℂ V) (W : Submodule ℂ V) (Z : Set ℂ) : Prop :=
  ∀ σ, C.preserves σ W → (∀ z ∈ Z, σ z = z) → C.onPlane σ A W

omit [FiniteDimensional ℂ V] in
theorem onPlane.shift {σ : ℂ ≃+* ℂ} (h : C.onPlane σ A W) (ha : σ a = a) :
    C.onPlane σ (A - a • 1) W := by
  intro v hv
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
    C.sub,C.scalar_action,h v hv,ha]

omit [FiniteDimensional ℂ V] in
theorem onPlane.unshift {σ : ℂ ≃+* ℂ} (h : C.onPlane σ (A - a • 1) W)
    (ha : σ a = a) : C.onPlane σ A W := by
  simpa only [neg_smul,sub_neg_eq_add,sub_add_cancel] using
    onPlane.shift C h (show σ (-a) = -a by rw [map_neg,ha])

variable [Fintype ι]

theorem extra (h : W.map A ≤ W) :
    let r := finrank ℂ (W.map A)
    ∃ Z : Set ℂ, Z.Finite ∧ Z.ncard ≤ 2*r*(finrank ℂ W-r) ∧
      ∀ σ, C.preserves σ W → (∀ z ∈ Z, σ z = z) →
        C.preserves σ (W.map A) ∧ (C.onPlane σ A (W.map A) → C.onPlane σ A W) := by
  let R := W.map A
  obtain ⟨b,hb⟩ := C.fixed_basis W
  obtain ⟨j,hj⟩ := quotient_generators h b
  let v := fun i ↦ (b (j i)).val
  obtain ⟨Z,hz,hs,he⟩ := C.flag_cost bot_le h
  obtain ⟨Y,hy,hr,hy'⟩ := C.fixed_vectors (W := R) (fun i ↦ A (v i))
    (fun i ↦ ⟨v i,(b (j i)).property,rfl⟩)
  refine ⟨Z ∪ Y,hz.union hy,?_,fun σ hσ hv ↦ ?_⟩
  · rw [finrank_bot,Nat.sub_zero] at hs
    refine (Set.ncard_union_le _ _).trans ((Nat.add_le_add hs hr).trans ?_)
    dsimp only [R]
    exact le_of_eq (by ring)
  have h₀ : C.preserves σ (⊥ : Submodule ℂ V) := by
    intro x hx
    rw [Submodule.mem_bot] at hx
    rw [Submodule.mem_bot,hx]
    apply C.injective
    funext i
    rw [C.coord,map_zero,Pi.zero_apply,map_zero]
  have hR := he σ h₀ hσ (fun z hz ↦ hv z (.inl hz))
  refine ⟨hR,fun ha x hx ↦ ?_⟩
  obtain ⟨c,hc⟩ := hj ⟨x,hx⟩
  have hh := ha _ hc
  have hy'' := hy' σ hR (fun z hz ↦ hv z (.inr hz))
  change C.act σ (A (x - ∑ i, c i • v i)) = A (C.act σ (x - ∑ i, c i • v i)) at hh
  have hf (i) : C.act σ (v i) = v i := hb σ hσ _
  simp only [map_sub,map_sum,map_smul,C.sub,C.combination,hy'',hf] at hh
  exact sub_left_inj.mp hh


theorem records.lift {Z : Set ℂ} (h : W.map (A-a • 1) ≤ W)
    (hz : C.records A (W.map (A-a • 1)) Z) (hf : Z.Finite) :
    let r := finrank ℂ (W.map (A-a • 1))
    ∃ Y : Set ℂ, Y.Finite ∧ Z ⊆ Y ∧ Y.ncard ≤ Z.ncard + 2*r*(finrank ℂ W-r) ∧
      ∀ σ, C.preserves σ W → (∀ z ∈ Y, σ z = z) → σ a = a → C.onPlane σ A W := by
  obtain ⟨Y,hy,hs,he⟩ := C.extra h
  refine ⟨Z ∪ Y,hf.union hy,Set.subset_union_left,(Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left hs _),fun σ hσ hv ha ↦ ?_⟩
  obtain ⟨hr,hg⟩ := he σ hσ (fun z hz ↦ hv z (.inr hz))
  exact onPlane.unshift C (hg (onPlane.shift C (hz σ hr (fun z hz ↦ hv z (.inl hz))) ha)) ha

end FiniteHilbert.Coordinates.Transport
