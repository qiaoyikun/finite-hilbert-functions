import FiniteHilbert.FlowStabilizer

/-!
# Eigenspaces of a nonscalar field on the forms of degree d

An eigenvector solves the preceding linear differential system with
one component. Thus every eigenspace has codimension at least N_{d-1}.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Flow

variable {H : HF} {r : ℕ}

variable (hd : 2 ≤ lastDegree H) (T : Square (embDim H))

def induced : Module.End ℂ (Forms (embDim H) (lastDegree H)) :=
  (fieldMap _ T).toLinearMap.restrict (fun _ hf ↦ field_form hd T hf)

theorem induced_apply (f : Forms (embDim H) (lastDegree H)) :
    (induced hd T f).val = fieldMap _ T f.val := rfl

theorem eigenspace_bound (ht : ¬ Scalar T) (t : ℂ) :
    finrank ℂ ((induced hd T).eigenspace t) +
      monomialCount (embDim H) (lastDegree H-1) ≤
      finrank ℂ (Forms (embDim H) (lastDegree H)) := by
  let B : Square 1 := fun _ _ ↦ t
  let S := solutions (fieldMap _ T) B (lastDegree H)
  let E := (induced hd T).eigenspace t
  have he (f : E) : (fun _ : Fin 1 ↦ f.val) ∈ S := by
    intro i
    rw [Fin.sum_univ_one]
    exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp f.property)
  let L : E →ₗ[ℂ] S :=
    { toFun := fun f ↦ ⟨_,he f⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hi : Function.Injective L := fun x y h ↦
    Subtype.ext (congrFun (congrArg Subtype.val h) 0)
  have hle : finrank ℂ E ≤ finrank ℂ S := by
    rw [← LinearMap.finrank_range_of_inj hi]
    exact Submodule.finrank_le _
  have hu := field_dimension ht B (d := lastDegree H) (by omega)
  rw [one_mul,one_mul] at hu
  rw [(forms_size _ _).2]
  exact (Nat.add_le_add_right hle _).trans hu

end FiniteHilbert.Terminal.Flow
