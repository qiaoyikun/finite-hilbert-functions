import FiniteHilbert.InvariantPlaneCost
import FiniteHilbert.ImageLoss

/-!
# Subtracting a uniform loss from the dimension of a Grassmannian
-/
noncomputable section
open HilbertModality Module
open FiniteHilbert.Parameters
namespace FiniteHilbert.Coordinates.Transport

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (C : Transport V ι)
variable {U W X : Submodule ℂ V}

theorem invariant_loss [Fintype ι] (A : Module.End ℂ V) {r q k : ℕ}
    (hw : W.map A ≤ W) (hd : finrank ℂ V = r+q)
    (he : finrank ℂ W = r) (hs : r ≤ q)
    (hr : k ≤ finrank ℂ (LinearMap.range A)) (hl : k ≤ finrank ℂ (LinearMap.ker A)) :
    ∃ Z : Set ℂ, Z.Finite ∧ Z.ncard + k*r ≤ r*q + k^2/2 ∧
      ∀ σ : ℂ ≃+* ℂ, C.commutes A σ → (∀ z ∈ Z, σ z = z) → C.preserves σ W := by
  obtain ⟨Z,hz,hc,hf⟩ := C.invariant_cost A hw
  have hi : W.map A ≤ LinearMap.range A := by
    rintro _ ⟨v,_,rfl⟩
    exact ⟨v,rfl⟩
  exact ⟨Z,hz,Terminal.Flow.image_loss hs (A.finrank_range_add_finrank_ker.trans hd)
    ((image_rank A W).trans he) (Submodule.finrank_mono hi)
    (Submodule.finrank_mono inf_le_right) hr hl hc,hf⟩

end FiniteHilbert.Coordinates.Transport
