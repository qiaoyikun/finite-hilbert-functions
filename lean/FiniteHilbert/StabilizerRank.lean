import FiniteHilbert.FlowStabilizer
import FiniteHilbert.PointProjection

/-!
# A lower bound on the linear stabilizer

The dimension of the space of generator images is bounded by that
of the linear stabilizer plus the free higher-order corrections.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Flow

variable {H : HF} {r : ℕ}

variable {a : Space H} {A : LocalModel} (Q : QuotientMap a A)

def generatorSpace :
    (stabilizer a × (Fin (embDim H) → powerSpace A 2)) →ₗ[ℂ]
      (Fin (embDim H) → A.carrier) where
  toFun x i := Q.π (lin H (x.1.val i)) + (x.2 i).val
  map_add' u v := by
    funext i
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,map_add]
    abel
  map_smul' c u := by
    funext i
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,
      RingHom.id_apply,map_smul,smul_add]

include Q in
theorem derivation_bound (h : Shape H r) (ha : HasHilbert A H) :
    finrank ℂ (Derivation ℂ A.carrier A.carrier) ≤
      finrank ℂ (stabilizer a) + embDim H * (H.drop 2).sum := by
  have hr : LinearMap.range (generatorValues Q.π) ≤ LinearMap.range (generatorSpace Q) := by
    rintro _ ⟨D,rfl⟩
    obtain ⟨T,ht⟩ := Q.linear_parts D
    have hs := stabilizes h Q D T ht
    choose z hz he using ht
    refine ⟨(⟨T,hs⟩,fun i ↦ ⟨_,Q.in_square (hz i)⟩),?_⟩
    funext i
    exact (map_add Q.π _ _).symm.trans (he i).symm
  rw [← LinearMap.finrank_range_of_inj (generatorValues_injective Q.π Q.onto)]
  refine (Submodule.finrank_mono hr).trans ((generatorSpace Q).finrank_range_le.trans ?_)
  simp [Module.finrank_prod,Module.finrank_pi_fintype,ha.power_rank]

theorem stabilizer_rank (h : Shape H r) {b : Classes H} (hp : classOf a = b) :
    embDim H ^ 2 ≤ fiberDimension b + finrank ℂ (stabilizer a) := by
  obtain ⟨π,hs,hm,hk⟩ := projection_of_point hp
  let P : QuotientMap a b.out.val := ⟨π,hs,hk,hm⟩
  have he : fiberDimension (Quotient.mk (algebraIsomorphism H) b.out) +
      finrank ℂ (Derivation ℂ b.out.val.carrier b.out.val.carrier) =
        embDim H * radicalDim H := (intrinsic_dimensions b.out.property).2
  have hr : radicalDim H = embDim H + (H.drop 2).sum := by
    simpa only [radicalDim,embDim,List.drop_one] using drop_sum_eq H 1
  rw [Quotient.out_eq,hr,mul_add,← sq] at he
  have := derivation_bound P h b.out.property
  omega

end FiniteHilbert.Terminal.Flow
