import FiniteHilbert.ImageLayers
import FiniteHilbert.LayerProfile

/-!
# Lifting a list of costs through one linear map
-/
noncomputable section
open HilbertModality Module
open FiniteHilbert.Parameters
namespace FiniteHilbert.Coordinates.Transport

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (C : Transport V ι)
variable {U W X : Submodule ℂ V}

variable {u : ℕ} {K : Subfield ℂ} {A D : Module.End ℂ V}

def Layered (u : ℕ) (K : Subfield ℂ) (X W : Submodule ℂ V) : Prop :=
  C.Profiled (Layers u) K X W

theorem layer_lift [Fintype ι] (hx : W ≤ X) (hw : W.map A ≤ W)
    (hd : finrank ℂ (X ⊓ LinearMap.ker A : Submodule ℂ V) ≤ u)
    (hc : ∀ σ, Fixes K ∅ σ → C.commutes A σ)
    (hp : ∀ σ, Fixes K ∅ σ → C.preserves σ X)
    (ih : C.Layered u K (X.map A) (W.map A)) :
    C.Layered u K X W := by
  apply C.profile_lift hx hw _ hc hp ih
  intro _ _ _ _ _ hl he
  exact hl.step (he.le.trans hd)

end FiniteHilbert.Coordinates.Transport
