import FiniteHilbert.FlagCoordinates

/-!
# Plane coordinates under coefficient automorphisms

A separating linear system of coordinates specifies how complex
automorphisms act. A single finite set of scalars suffices for all
automorphisms that preserve the two ends of an interval of subspaces.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Coordinates

variable {V ι : Type} [AddCommGroup V] [Module ℂ V]
variable {U W X : Submodule ℂ V}

structure Transport (V ι : Type) [AddCommGroup V] [Module ℂ V] where
  read : V →ₗ[ℂ] (ι → ℂ)
  injective : Function.Injective read
  act : (ℂ ≃+* ℂ) → V → V
  coord (σ x i) : read (act σ x) i = σ (read x i)

namespace Transport

variable (C : Transport V ι) (σ : ℂ ≃+* ℂ)

def preserves (W : Submodule ℂ V) := ∀ x ∈ W, C.act σ x ∈ W

theorem sub (x y : V) : C.act σ (x-y) = C.act σ x - C.act σ y := by
  apply C.injective
  funext i
  simp only [C.coord,map_sub,Pi.sub_apply]

theorem combination {m : ℕ} (c : Vec m) (v : Fin m → V) :
    C.act σ (∑ i, c i • v i) = ∑ i, σ (c i) • C.act σ (v i) := by
  apply C.injective
  funext l
  simp only [C.coord,map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,map_mul]

theorem of_generators (hu : C.preserves σ U) {m : ℕ} (v : Fin m → V) (hv : ∀ i, v i ∈ W)
    (hg : ∀ x : W, ∃ c : Vec m, x.val - ∑ i, c i • v i ∈ U)
    (h : U ≤ W) (he : ∀ i, C.act σ (v i) = v i) : C.preserves σ W := by
  intro x hx
  obtain ⟨c,hc⟩ := hg ⟨x,hx⟩
  have hi := h (hu _ hc)
  rw [C.sub,C.combination] at hi
  simp only [he] at hi
  exact (Submodule.sub_mem_iff_left _ (W.sum_mem (fun i _ ↦ W.smul_mem _ (hv i)))).mp hi

end Transport

end FiniteHilbert.Coordinates
