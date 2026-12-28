import FiniteHilbert.TerminalEvaluation

/-!
# Diagonal relations and their first variations in the last layer
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H : HF} {r : ℕ}
variable (c : Vec (embDim H)) (T : Fin (embDim H) → Vec (embDim H))


def diagonal (H : HF) : Vec (embDim H) →ₗ[ℂ] W H where
  toFun c := ∑ i, c i • purePower H (basisVector i)
  map_add' u v := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a u := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
    Finset.smul_sum,mul_smul]

theorem diagonal_val :
    (diagonal H c).val = ∑ i, c i • truncVar H i ^ lastDegree H := by
  change (W H).subtype (∑ i, c i • purePower H (basisVector i)) = _
  rw [map_sum]
  simp only [map_smul,Submodule.subtype_apply,purePower,lin_basis]

def variedPower (hd : 2 ≤ lastDegree H) (i : Fin (embDim H)) (x : Vec (embDim H)) :
    W H := by
  refine ⟨truncVar H i ^ (lastDegree H - 1) * lin H x,?_⟩
  have h := Ideal.mul_mem_mul (Ideal.pow_mem_pow (truncVar_mem H i) (lastDegree H - 1))
    (lin_mem x)
  rw [← pow_succ,Nat.sub_add_cancel (by omega)] at h
  exact h

def variation (hd : 2 ≤ lastDegree H) (c : Vec (embDim H))
    (T : Fin (embDim H) → Vec (embDim H)) : W H :=
  ∑ i, c i • variedPower hd i (T i)

variable (hd : 2 ≤ lastDegree H)

theorem variation_val :
    (variation hd c T).val =
      ∑ i, c i • (truncVar H i ^ (lastDegree H-1) * lin H (T i)) := by
  change (W H).subtype (∑ i, c i • variedPower hd i (T i)) = _
  simp only [map_sum,map_smul,Submodule.subtype_apply,variedPower]

theorem sample_diagonal (y : Vec (embDim H)) :
    sample y (diagonal H c) = ∑ i, c i * y i ^ lastDegree H := by
  change sample y (∑ i, c i • purePower H (basisVector i)) = _
  simp only [map_sum,map_smul,sample_power,SymSq.dual_basis,smul_eq_mul]

theorem sample_varied (i : Fin (embDim H)) (x y : Vec (embDim H)) :
    sample y (variedPower hd i x) = y i ^ (lastDegree H-1) * SymSq.dual _ x y := by
  let p : Poly (embDim H) := MvPolynomial.X i ^ (lastDegree H-1) * linearForm x
  have hh : p.IsHomogeneous (lastDegree H) := by
    have h := ((MvPolynomial.isHomogeneous_X ℂ i).pow (lastDegree H-1)).mul
      (linearForm_homogeneous x)
    simpa only [one_mul,Nat.sub_add_cancel (by omega : 1 ≤ lastDegree H)] using h
  have hx : (variedPower hd i x).val = proj H p := by
    unfold p
    rw [map_mul,map_pow,linearForm_proj]
    rfl
  change MvPolynomial.aeval y (part (le_refl (lastDegree H)) (variedPower hd i x).val) = _
  rw [hx,part_proj,MvPolynomial.homogeneousComponent_of_mem hh,if_pos rfl]
  simp only [p,map_mul,map_pow,MvPolynomial.aeval_X,eval_linear]

theorem sample_variation (y : Vec (embDim H)) :
    sample y (variation hd c T) =
      ∑ i, c i * (y i ^ (lastDegree H-1) * SymSq.dual _ (T i) y) := by
  simp only [variation,map_sum,map_smul,smul_eq_mul,sample_varied]

/-- Apply only the necessary first variations of diagonal relations. -/
def DiagonalTest (hd : 2 ≤ lastDegree H) (S : Submodule ℂ (W H)) : Prop :=
  ∀ T : Fin (embDim H) → Vec (embDim H),
    (∀ c, diagonal H c ∈ S → variation hd c T ∈ S) →
      ∃ a : ℂ, ∀ i, T i = a • basisVector i

end FiniteHilbert.Terminal
