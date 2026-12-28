import FiniteHilbert.StabilizerLift

/-!
# Exact stabilizer and orbit dimensions on terminal profiles

All higher-order generator corrections are free, independently of
the linear part. The relation ideal contributes no linear terms.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Flow

variable {H : HF} {r : ℕ} {a : Space H} {A : LocalModel}

variable (h : Shape H r) (Q : QuotientMap a A)

include h in
theorem first_injective {v : Vec (embDim H)} (hv : Q.π (lin H v) ∈ powerSpace A 2) :
    v = 0 := by
  obtain ⟨p,hp,he⟩ := correction Q ⟨_,hv⟩
  have hk : lin H v - proj H p ∈ a.J := (Q.kernel _).mp (by rw [map_sub,he]; exact sub_self _)
  obtain ⟨f,hf⟩ := split_kernel h (a := a) (p := linearForm v-p)
    (by rw [map_sub,linearForm_proj]; exact hk)
  have h₁ : linearForm v ∈ variableIdeal (embDim H) ^ 2 := by
    rw [← sub_add_cancel (linearForm v) p,← sub_add_cancel (linearForm v - p) f.val.val]
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) hp
    · exact Ideal.pow_le_pow_right (h.degree.trans (Nat.le_succ _)) hf
    exact Ideal.pow_le_pow_right h.degree (homogeneous_mem_variable_power f.val.property)
  have hz := component_zero_of_mem_variable_power h₁ (show 1 < 2 by decide)
  rw [homogeneousComponent_of_mem (linearForm_homogeneous v),if_pos rfl] at hz
  funext i
  rw [← read_linear v i,hz,map_zero]; rfl

include h in
theorem free_generators : Function.Injective (generatorSpace Q) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨T,u⟩ he
  have ht (i) : Q.π (lin H (T.val i)) + (u i).val = 0 := congrFun he i
  have hs : T = 0 := by
    apply Subtype.ext
    funext i
    apply first_injective h Q
    rw [eq_neg_of_add_eq_zero_left (ht i)]
    exact Submodule.neg_mem _ (u i).property
  subst T
  have hu : u = 0 := by
    funext i
    exact Subtype.ext (by simpa using ht i)
  rw [hu]
  rfl

include h in
theorem generator_range :
    LinearMap.range (generatorValues Q.π) = LinearMap.range (generatorSpace Q) := by
  apply le_antisymm
  · rintro _ ⟨D,rfl⟩
    obtain ⟨T,ht⟩ := Q.linear_parts D
    have hs := stabilizes h Q D T ht
    choose z hz he using ht
    refine ⟨(⟨T,hs⟩,fun i ↦ ⟨_,Q.in_square (hz i)⟩),?_⟩
    funext i
    exact (map_add Q.π _ _).symm.trans (he i).symm
  rintro _ ⟨⟨T,u⟩,rfl⟩
  exact lift_assignment h Q T u

def derivationCoordinates (h : Shape H r) :
    Derivation ℂ A.carrier A.carrier ≃ₗ[ℂ]
      (stabilizer a × (Fin (embDim H) → powerSpace A 2)) :=
  (LinearEquiv.ofInjective (generatorValues Q.π) (generatorValues_injective _ Q.onto)).trans
    ((LinearEquiv.ofEq _ _ (generator_range h Q)).trans
      (LinearEquiv.ofInjective (generatorSpace Q) (free_generators h Q)).symm)

include Q h in
theorem derivation_dimension (ha : HasHilbert A H) :
    finrank ℂ (Derivation ℂ A.carrier A.carrier) =
      finrank ℂ (stabilizer a) + embDim H * (H.drop 2).sum := by
  rw [(derivationCoordinates Q h).finrank_eq]
  simp [Module.finrank_prod,Module.finrank_pi_fintype,ha.power_rank]

include h in
theorem stabilizer_dimension {b : Classes H} (hp : classOf a = b) :
    fiberDimension b + finrank ℂ (stabilizer a) = embDim H ^ 2 := by
  obtain ⟨π,hs,hm,hk⟩ := projection_of_point hp
  let P : QuotientMap a b.out.val := ⟨π,hs,hk,hm⟩
  have he : fiberDimension (Quotient.mk (algebraIsomorphism H) b.out) +
      finrank ℂ (Derivation ℂ b.out.val.carrier b.out.val.carrier) =
        embDim H * radicalDim H := (intrinsic_dimensions b.out.property).2
  have hr : radicalDim H = embDim H + (H.drop 2).sum := by
    simpa only [radicalDim,embDim,List.drop_one] using drop_sum_eq H 1
  rw [Quotient.out_eq,hr,mul_add,← sq,derivation_dimension h P b.out.property] at he
  omega

end FiniteHilbert.Terminal.Flow
