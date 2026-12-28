import FiniteHilbert.TerminalTrunc

/-!
# The fixed-function presentation locus is a Grassmannian

No homogeneity is assumed. The dimensions in degrees one and d
force the entire ideal into the last power.
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module
namespace FiniteHilbert.Terminal

variable {H : HF} {r : ℕ}

abbrev plain {H : HF} (I : Ideal (Trunc H)) := I.restrictScalars ℂ

theorem balance (I : Ideal (Trunc H)) (i : ℕ) :
    finrank ℂ (quotientPower H I i) +
    finrank ℂ (power H i ⊓ plain I : Submodule ℂ (Trunc H)) = finrank ℂ (power H i) := by
  have := finiteDimensional_trunc H
  let π := (Ideal.Quotient.mkₐ ℂ I).toLinearMap
  have hk : LinearMap.ker π = plain I := by
    ext
    exact Ideal.Quotient.eq_zero_iff_mem
  have he : (power H i).map π = quotientPower H I i := by
    ext x
    change (∃ z ∈ plusIdeal H ^ i, Ideal.Quotient.mk I z = x) ↔
      x ∈ Ideal.map (Ideal.Quotient.mk I) (plusIdeal H ^ i)
    rw [Ideal.mem_map_iff_of_surjective _ (Ideal.Quotient.mk_surjective (I := I))]
  rw [← he,← hk]
  exact ranks π (power H i)

theorem Shape.subspace (h : Shape H r) {I : Ideal (Trunc H)} (hi : I ∈ Y H) :
    plain I ≤ W H ∧ finrank ℂ (plain I) = r := by
  have := finiteDimensional_trunc H
  have hd := h.degree
  have key (i) (hl : 1 ≤ i) (hu : i ≤ lastDegree H) :
      finrank ℂ (power H i ⊓ plain I : Submodule ℂ (Trunc H)) = r := by
    have he := balance I i
    rw [hi.2.2 i hl (by omega),h.ranks i hl hu] at he
    exact Nat.add_left_cancel he
  have h₁ : plain I ≤ power H 1 := fun _ hz ↦ Ideal.pow_le_pow_right
    (by decide : 1 ≤ 2) (hi.2.1 hz)
  have hr := key 1 le_rfl (by omega)
  rw [inf_eq_right.mpr h₁] at hr
  refine ⟨inf_eq_right.mp (Submodule.eq_of_le_of_finrank_eq inf_le_right ?_),hr⟩
  exact (key _ (by omega) le_rfl).trans hr.symm

theorem Shape.mem (h : Shape H r) {I : Ideal (Trunc H)}
    (hi : plain I ≤ W H) (hr : finrank ℂ (plain I) = r) : I ∈ Y H := by
  have hl (i : ℕ) (he : i ≤ lastDegree H) : plain I ≤ power H i :=
    fun _ hz ↦ Ideal.pow_le_pow_right he (hi hz)
  refine ⟨h.well,fun _ hz ↦ hl 2 h.degree hz,fun i hi₁ hi₂ ↦ ?_⟩
  have he := balance I i
  by_cases hi' : i ≤ lastDegree H
  · rw [inf_eq_right.mpr (hl _ hi'),hr,h.ranks _ hi₁ hi'] at he
    exact Nat.add_right_cancel he
  obtain rfl : i = lastDegree H+1 := by omega
  have h₀ : power H (lastDegree H+1) = ⊥ := by
    ext x
    change x ∈ plusIdeal H ^ (lastDegree H+1) ↔ x = 0
    rw [plusIdeal_nilpotent,Ideal.mem_bot]
  rw [h₀,bot_inf_eq,finrank_bot,add_zero] at he
  rw [he,List.drop_eq_nil_of_le (by unfold lastDegree; omega)]
  rfl

theorem Shape.mem_iff (h : Shape H r) (I : Ideal (Trunc H)) :
    I ∈ Y H ↔ plain I ≤ W H ∧ finrank ℂ (plain I) = r :=
  ⟨h.subspace,fun hi ↦ h.mem hi.1 hi.2⟩

end FiniteHilbert.Terminal
