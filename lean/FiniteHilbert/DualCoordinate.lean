import FiniteHilbert.TerminalLine
import FiniteHilbert.TerminalQuotient

/-! A single equation and the coordinate on the last power of its polar quotient. -/
noncomputable section
open HilbertModality Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H K : HF} {A : LocalModel} {b : Space K}

theorem QuotientMap.top_mem (Q : QuotientMap b A) (v : W K) :
    Q.π v.val ∈ maximal A ^ lastDegree K := by
  rw [← Q.radical,← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ v.property

variable (h : Paired H K) (s : Shape H 1) {z : W H} (hz : z ≠ 0)
  (Q : QuotientMap (h.opposite (s.line hz)) A)

set_option synthInstance.maxHeartbeats 80000

theorem Paired.dual_zero (v : W K) : Q.π v.val = 0 ↔ h.polar z v = 0 := by
  rw [Q.kernel]
  change v ∈ plane (h.opposite (s.line hz)) ↔ _
  rw [h.plane_opposite,s.plane_line,h.mem_perp]
  constructor
  · exact fun hs ↦ hs z (Submodule.subset_span rfl)
  intro hv w hw
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [h.polar.map_smul,LinearMap.smul_apply,hv,smul_zero]

set_option maxHeartbeats 600000 in
theorem Paired.dual_coordinate :
    ∃ w : A.carrier, w ∈ maximal A ^ lastDegree K ∧ w ≠ 0 ∧
      ∀ v : W K, Q.π v.val = h.polar z v • w := by
  have hn : h.polar z ≠ 0 := fun he ↦ hz (h.polar.injective
    (he.trans h.polar.map_zero.symm))
  obtain ⟨u,hu⟩ : ∃ u, h.polar z u ≠ 0 := by
    by_contra! he
    exact hn (LinearMap.ext he)
  let v := (h.polar z u)⁻¹ • u
  have hv : h.polar z v = 1 := by
    unfold v
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hu]
  refine ⟨Q.π v.val,Q.top_mem v,mt (h.dual_zero s hz Q v).mp (hv.trans_ne one_ne_zero),?_⟩
  intro x
  have he : Q.π (x - h.polar z x • v).val = 0 := by
    rw [h.dual_zero s hz,map_sub,map_smul,smul_eq_mul,hv,mul_one,sub_self]
  rwa [Submodule.coe_sub,Submodule.coe_smul,map_sub,map_smul,sub_eq_zero] at he

theorem Paired.powers_coordinate :
    ∃ w : A.carrier, w ∈ maximal A ^ lastDegree K ∧ w ≠ 0 ∧
      ∀ y : Vec (embDim K), Q.π (PlaneCubic.lin K y) ^ lastDegree K =
        sample (identifyVec h.letters.symm y) z • w := by
  obtain ⟨w,hm,hn,he⟩ := h.dual_coordinate s hz Q
  refine ⟨w,hm,hn,fun y ↦ ?_⟩
  rw [← map_pow,← h.polar_power]
  exact he (purePower K y)

end FiniteHilbert.Terminal
