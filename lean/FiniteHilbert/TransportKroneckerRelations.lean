import FiniteHilbert.KroneckerRelations

/-! Transport all integral-slope relations by an input isomorphism. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}

theorem move_relations {e : U ≃ₗ[ℂ] V} (he : ∀ x y, F x y = G (e x) (e y))
    (x : Fin j → U) : x ∈ relations F j ↔ (fun i ↦ e (x i)) ∈ relations G j := by
  rw [mem_relations,mem_relations]
  rw [← map_sum]
  simp only [kernel_iff he]

theorem Congruent.defect_eq (h : Congruent F G) (j : ℕ) :
    defect F j = defect G j := by
  obtain ⟨e,he⟩ := h
  let g : (Fin j → U) ≃ₗ[ℂ] (Fin j → V) :=
    { toFun x := fun i ↦ e (x i)
      invFun y := fun i ↦ e.symm (y i)
      left_inv _ := funext fun _ ↦ e.symm_apply_apply _
      right_inv _ := funext fun _ ↦ e.apply_symm_apply _
      map_add' _ _ := funext fun _ ↦ map_add e _ _
      map_smul' _ _ := funext fun _ ↦ map_smul e _ _ }
  exact subspace_dim g (S := relations F j) (T := relations G j) (move_relations he)

end FiniteHilbert.Segre.Kronecker
