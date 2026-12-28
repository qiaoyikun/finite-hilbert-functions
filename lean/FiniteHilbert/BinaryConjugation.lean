import FiniteHilbert.BinaryLaws
import FiniteHilbert.ScalarConjugate
import FiniteHilbert.SingleBinaryTwist
import FiniteHilbert.ConjugateOrder
import FiniteHilbert.ModuliField

/-!
# Equivariance under all field automorphisms of the complex numbers
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal FiniteHilbert.ScalarTail
open FiniteHilbert.SingleBinary FiniteHilbert.Parameters FiniteHilbert.Moduli
namespace FiniteHilbert.BinaryForms

variable {d : ℕ} (hd : 2 ≤ d) (σ : ℂ ≃+* ℂ)

theorem twist_relBasis (i : Index d) : twist σ _ (relBasis hd i) = relBasis hd i := by
  rw [relBasis,Basis.reindex_apply,Pi.basisFun_apply]
  exact twist_basis σ _

theorem twist_terminal (i : Idx d d) :
    twist σ _ (terminalFrame hd i) = terminalFrame hd i := by
  rw [terminalFrame,Basis.reindex_apply,Pi.basisFun_apply]
  exact twist_basis σ _

theorem twist_replacement (t : ℕ → ℂ) :
    twist σ _ (replacement hd t) = replacement hd (σ ∘ t) := by
  rw [replacement,map_neg,map_sum,replacement]
  simp only [LinearEquiv.map_smulₛₗ,twist_relBasis,weight,map_mul,map_natCast,Function.comp_apply]
  rfl

theorem conjugate_relation (t : ℕ → ℂ) :
    conjugate σ (relationLaw hd t) = relationLaw hd (σ ∘ t) := by
  rw [relationLaw,relationLaw,conjugate_product σ (twist_relBasis hd σ),twist_replacement]

theorem conjugate_output (t : ℕ → ℂ) :
    conjugate σ (outputLaw hd t) = outputLaw hd (σ ∘ t) :=
  conjugate_scalar σ (twist_terminal hd σ) _

theorem twist_relation (t : ℕ → ℂ) :
    twistOrder σ _ (atRelation hd t) = atRelation hd (σ ∘ t) := by
  rw [relation_ofLaw,relation_ofLaw]
  exact (twistClass_law σ _).trans (congrArg ofLaw (Subtype.ext (conjugate_relation hd σ t)))

theorem twist_output (t : ℕ → ℂ) :
    twistOrder σ _ (atOutput hd t) = atOutput hd (σ ∘ t) := by
  rw [output_ofLaw,output_ofLaw]
  exact (twistClass_law σ _).trans (congrArg ofLaw (Subtype.ext (conjugate_output hd σ t)))

theorem twist_dual (a : Classes (relations d)) :
    (duality hd).dual (twistOrder σ _ a) = twistOrder σ _ ((duality hd).dual a) := by
  obtain ⟨t,rfl⟩ := atRelation_surjective hd a
  rw [twist_relation]
  exact (twist_output hd σ t).symm

theorem moduli_eq (k : Subfield ℂ) (a : Classes (relations d)) :
    moduliField k ((duality hd).dual a) = moduliField k a :=
  moduliField_of_injective (duality hd).dualEquiv.injective (fun σ _ ↦ twist_dual hd σ) a

theorem moduli_eq_inputs (k : Subfield ℂ) (t : ℕ → ℂ) :
    moduliField k (atOutput hd t) = moduliField k (atRelation hd t) :=
  moduli_eq hd k _

end FiniteHilbert.BinaryForms
