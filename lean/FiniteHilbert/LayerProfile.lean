import FiniteHilbert.ImageLift
import FiniteHilbert.OperatorField

/-!
# Lifting arbitrary dimension and count restrictions through one linear map
-/
noncomputable section
open HilbertModality Module
open FiniteHilbert.Parameters
namespace FiniteHilbert.Coordinates.Transport

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (C : Transport V ι)
variable {U W X : Submodule ℂ V}

variable {K : Subfield ℂ} {A D : Module.End ℂ V}

def Profiled (P : ℕ → ℕ → ℕ → Prop) (K : Subfield ℂ) (X W : Submodule ℂ V) : Prop :=
  ∃ (c : ℕ) (Z : Set ℂ), Z.Finite ∧ Z.ncard ≤ c ∧
    P (finrank ℂ W) (finrank ℂ X - finrank ℂ W) c ∧
    ∀ σ, Fixes K Z σ → C.preserves σ W

theorem profile_lift [Fintype ι] {P Q : ℕ → ℕ → ℕ → Prop}
    (hx : W ≤ X) (hw : W.map A ≤ W)
    (hd : ∀ {m q c a b : ℕ}, P m q c →
      a+b = finrank ℂ (X ⊓ LinearMap.ker A : Submodule ℂ V) →
      Q (m+a) (q+b) (c+a*b))
    (hc : ∀ σ, Fixes K ∅ σ → C.commutes A σ)
    (hp : ∀ σ, Fixes K ∅ σ → C.preserves σ X)
    (ih : C.Profiled P K (X.map A) (W.map A)) :
    C.Profiled Q K X W := by
  obtain ⟨c,Z,hz,hs,hl,hf⟩ := ih
  obtain ⟨Y,hy,hy',hg⟩ := C.lift_cost A hx hw
  let a := finrank ℂ (W ⊓ LinearMap.ker A : Submodule ℂ V)
  let d := finrank ℂ (X ⊓ LinearMap.ker A : Submodule ℂ V)
  refine ⟨c + a*(d-a),Z ∪ Y,hz.union hy,(Set.ncard_union_le _ _).trans
    (Nat.add_le_add hs hy'),?_,fun σ he ↦ ?_⟩
  · have ha : a ≤ d := Submodule.finrank_mono (inf_le_inf_right _ hx)
    have hi : finrank ℂ (W.map A) ≤ finrank ℂ (X.map A) :=
      Submodule.finrank_mono (Submodule.map_mono hx)
    have hl' := hd (a := a) (b := d-a) hl (Nat.add_sub_of_le ha)
    have hm : finrank ℂ (W.map A) + a = finrank ℂ W := image_rank A W
    have hn : finrank ℂ (X.map A) + d = finrank ℂ X := image_rank A X
    rwa [hm,show finrank ℂ (X.map A) - finrank ℂ (W.map A) + (d-a) =
      finrank ℂ X - finrank ℂ W by omega] at hl'
  have he' := he.mono (Set.empty_subset _)
  exact hg σ (hc σ he') (hp σ he') (hf σ (he.mono Set.subset_union_left))
    (fun z hz ↦ he.2 z (.inr hz))

end FiniteHilbert.Coordinates.Transport
