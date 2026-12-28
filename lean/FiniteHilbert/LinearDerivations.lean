import FiniteHilbert.LocalDerivations
import FiniteHilbert.TerminalForms

/-!
# A lower bound from the linear action of derivations

A derivation is determined on the generators. If each derivation
is scalar on their classes modulo the square of the maximal ideal,
the space of possible images has dimension at most 1+n(D-n).
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H : HF} {r : ℕ}
variable {A : LocalModel} (π : Trunc H →ₐ[ℂ] A.carrier)


def generatorValues : Derivation ℂ A.carrier A.carrier →ₗ[ℂ] (Fin (embDim H) → A.carrier) where
  toFun D i := D (π (truncVar H i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem generatorValues_injective (hs : Function.Surjective π) :
    Function.Injective (generatorValues π) := by
  intro D E h
  apply Derivation.ext
  intro a
  obtain ⟨x,rfl⟩ := hs a
  obtain ⟨p,rfl⟩ := projects x
  induction p using MvPolynomial.induction_on with
  | C c =>
    change D (π (proj H (algebraMap ℂ _ c))) = E (π (proj H (algebraMap ℂ _ c)))
    rw [AlgHom.commutes,AlgHom.commutes,D.map_algebraMap,E.map_algebraMap]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    have hi : D (π (proj H (MvPolynomial.X i))) = E (π (proj H (MvPolynomial.X i))) :=
      congrFun h i
    rw [map_mul,map_mul,D.leibniz,E.leibniz,hp,hi]

def scalarValues :
    (ℂ × (Fin (embDim H) → powerSpace A 2)) →ₗ[ℂ] (Fin (embDim H) → A.carrier) where
  toFun x i := x.1 • π (truncVar H i) + (x.2 i).val
  map_add' u v := by
    funext i
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,add_smul]
    abel
  map_smul' c u := by
    funext i
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,
      RingHom.id_apply,smul_assoc,smul_add]

def ScalarLinear : Prop :=
  ∀ D : Derivation ℂ A.carrier A.carrier, ∃ c : ℂ,
    ∀ i, D (π (truncVar H i)) - c • π (truncVar H i) ∈ powerSpace A 2

theorem scalar_rank (ha : HasHilbert A H) (hs : Function.Surjective π) (h : ScalarLinear π) :
    finrank ℂ (Derivation ℂ A.carrier A.carrier) ≤ 1 + embDim H * (H.drop 2).sum := by
  have hr : LinearMap.range (generatorValues π) ≤ LinearMap.range (scalarValues π) := by
    rintro _ ⟨D,rfl⟩
    obtain ⟨c,hc⟩ := h D
    refine ⟨(c,fun i ↦ ⟨_,hc i⟩),?_⟩
    funext i
    exact add_sub_cancel _ _
  rw [← LinearMap.finrank_range_of_inj (generatorValues_injective π hs)]
  refine (Submodule.finrank_mono hr).trans ((scalarValues π).finrank_range_le.trans ?_)
  simp [Module.finrank_prod,Module.finrank_pi_fintype,ha.power_rank]

theorem scalar_orbit (ha : HasHilbert A H) (hs : Function.Surjective π) (h : ScalarLinear π) :
    ∃ x : Classes H, embDim H ^ 2 - 1 ≤ fiberDimension x := by
  let x : Classes H := Quotient.mk (algebraIsomorphism H) ⟨A,ha⟩
  refine ⟨x,?_⟩
  have hd : fiberDimension x + finrank ℂ (Derivation ℂ A.carrier A.carrier) =
      embDim H * radicalDim H := (intrinsic_dimensions ha).2
  have hr : radicalDim H = embDim H + (H.drop 2).sum := by
    simpa only [radicalDim,embDim,List.drop_one] using drop_sum_eq H 1
  rw [hr,mul_add,← sq] at hd
  have := scalar_rank π ha hs h
  omega

end FiniteHilbert.Terminal
