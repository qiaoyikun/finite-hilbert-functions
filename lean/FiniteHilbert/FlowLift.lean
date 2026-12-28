import FiniteHilbert.FlowPowers
import FiniteHilbert.TerminalQuotient

/-!
# Differentiating top-degree equations

On the last power, a derivation depends only on its linear part T on
the generators. The terms of order at least two disappear by truncation.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Flow

variable {H : HF} {r : ℕ}

variable {a : Space H} {A : LocalModel}
variable (Q : QuotientMap a A) (D : Derivation ℂ A.carrier A.carrier)
variable (T : Square (embDim H))
variable (hT : ∀ i, ∃ z ∈ plusIdeal H ^ 2,
    D (Q.π (truncVar H i)) = Q.π (lin H (T i) + z))

include hT

theorem lift_linear (x : Vec (embDim H)) : ∃ z ∈ plusIdeal H ^ 2,
    D (Q.π (lin H x)) = Q.π (proj H (fieldMap _ T (linearForm x)) + z) := by
  choose z hz he using hT
  refine ⟨∑ i, x i • z i,?_,?_⟩
  · exact ((plusIdeal H ^ 2).restrictScalars ℂ).sum_mem fun i _ ↦
      Submodule.smul_mem _ _ (hz i)
  rw [field_linear,map_sum,← linearForm_proj (H := H) x,linearForm,map_sum,map_sum,map_sum,
    ← Finset.sum_add_distrib,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul,linearForm_proj,D.map_smul,← smul_add]
  change x i • D (Q.π (truncVar H i)) = _
  rw [he]

theorem lift_power (hd : 2 ≤ lastDegree H) (x : Vec (embDim H)) :
    D (Q.π (proj H (linearForm x ^ lastDegree H))) =
      Q.π (proj H (fieldMap _ T (linearForm x ^ lastDegree H))) := by
  obtain ⟨z,hz,he⟩ := lift_linear Q D T hT x
  have hk : lin H x ^ (lastDegree H-1) * z = 0 := by
    have h := Ideal.mul_mem_mul (Ideal.pow_mem_pow (lin_mem x) (lastDegree H-1)) hz
    rwa [← pow_add,show lastDegree H-1+2 = lastDegree H+1 by omega,plusIdeal_nilpotent,
      Ideal.mem_bot] at h
  rw [map_pow,linearForm_proj,map_pow,D.leibniz_pow,he,smul_eq_mul,← map_pow,← map_mul,
    mul_add,hk,add_zero,Derivation.leibniz_pow,smul_eq_mul,map_nsmul,map_nsmul,
    map_mul (proj H),map_pow,linearForm_proj]

theorem lift_form (hd : 2 ≤ lastDegree H) {f : Poly (embDim H)}
    (hf : f ∈ Terminal.Forms H) :
    D (Q.π (proj H f)) = Q.π (proj H (fieldMap _ T f)) := by
  have h := forms_span hf
  clear hf
  induction h using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨x,rfl⟩ := hg
    exact lift_power Q D T hT hd x
  | zero => simp
  | add f g _ _ hf hg => simp only [map_add,hf,hg]
  | smul c f _ hf => simp only [map_smul,Derivation.map_smul,hf]

end FiniteHilbert.Terminal.Flow
