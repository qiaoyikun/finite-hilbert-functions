import FiniteHilbert.TerminalQuotient
import FiniteHilbert.DiagonalRelations

/-!
# Differentiating diagonal relations detects a maximal orbit

No sufficiency assertion about the linearized equations is required.
Higher corrections to a generator land above the truncation degree
when multiplied by the (d-1)st power.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H : HF} {r : ℕ}
variable (hd : 2 ≤ lastDegree H)
variable (c : Vec (embDim H)) (T : Fin (embDim H) → Vec (embDim H))
variable {a : Space H} {A : LocalModel}
variable (Q : QuotientMap a A) (D : Derivation ℂ A.carrier A.carrier)

include hd in
theorem kills_square (i : Fin (embDim H)) {z : Trunc H} (hz : z ∈ plusIdeal H ^ 2) :
    truncVar H i ^ (lastDegree H-1) * z = 0 := by
  have h := Ideal.mul_mem_mul (Ideal.pow_mem_pow (truncVar_mem H i) (lastDegree H-1)) hz
  rwa [← pow_add,show lastDegree H-1+2 = lastDegree H+1 by omega,plusIdeal_nilpotent,
    Ideal.mem_bot] at h

variable (hT : ∀ i, ∃ z ∈ plusIdeal H ^ 2,
    D (Q.π (truncVar H i)) = Q.π (lin H (T i) + z))

include hT

theorem differentiate :
    D (Q.π (diagonal H c).val) = (lastDegree H : ℂ) • Q.π (variation hd c T).val := by
  rw [diagonal_val,variation_val,map_sum,map_sum,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨z,hz,h⟩ := hT i
  rw [map_smul,D.map_smul,map_smul,map_pow,D.leibniz_pow,h,smul_eq_mul,← map_pow,
    ← map_mul,mul_add,kills_square hd i hz,add_zero,Nat.cast_smul_eq_nsmul,
    smul_comm (lastDegree H) (c i)]

theorem relation_test (hc : diagonal H c ∈ plane a) : variation hd c T ∈ plane a := by
  have h := differentiate hd c T Q D hT
  rw [(Q.kernel _).mpr ((plane_mem _ _).mp hc),map_zero] at h
  have hd' : (lastDegree H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (Q.kernel _).mp ((smul_eq_zero.mp h.symm).resolve_left hd')

omit hT in
theorem forces_scalar (h : DiagonalTest hd (plane a)) : ScalarLinear Q.π := by
  intro E
  obtain ⟨U,hU⟩ := Q.linear_parts E
  obtain ⟨u,hu⟩ := h U (fun v hv ↦ relation_test hd v U Q E hU hv)
  refine ⟨u,fun i ↦ ?_⟩
  obtain ⟨z,hz,hz'⟩ := hU i
  rw [hz',hu,map_smul,lin_basis,map_add,map_smul,add_sub_cancel_left]
  exact Q.in_square hz

omit hT in
theorem DiagonalTest.exists_orbit (h : DiagonalTest hd (plane a)) :
    ∃ x : Classes H, embDim H ^ 2 - 1 ≤ fiberDimension x := by
  obtain ⟨B,hB,⟨q⟩⟩ := exists_quotient a
  exact scalar_orbit q.π hB q.onto (forces_scalar hd q h)

end FiniteHilbert.Terminal
