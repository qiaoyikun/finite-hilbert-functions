import FiniteHilbert.ProperSubfield
import FiniteHilbert.RationalDomains

/-!
# Rational labels for the closed vertices

The integral representative of a closed class makes it fixed under
every field automorphism. The coefficient invariant of the class
itself is consequently rational, even though its selected tables
need not be rational.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace FiniteHilbert.Parameters

theorem DefinedOver.singleton {ι : Type} [Fintype ι] {k : Subfield ℂ} {x : ι → ℂ}
    (h : Set.range x ⊆ k) : DefinedOver k {x} := by
  let y (i : ι) : k := ⟨x i,h (Set.mem_range_self i)⟩
  convert DefinedOver.iInter (fun i ↦ DefinedOver.eqn (MvPolynomial.X i - C (y i))) using 1
  ext z
  simp only [Set.mem_singleton_iff,Set.mem_iInter,Set.mem_setOf_eq,map_sub,aeval_X,
    aeval_C,sub_eq_zero,_root_.funext_iff]
  rfl

variable {H : HF} (a : Monomial.Closed H)

theorem closed_fixed (σ : ℂ ≃+* ℂ) : twistOrder σ H a.val = a.val :=
  (fixes_prime σ).class_of_form ((Descent.closed_integral a).extend _)

theorem closed_field (k : Subfield ℂ) : moduliField k a.val = k :=
  le_antisymm (moduliField_le_of_form le_rfl ((Descent.closed_integral a).extend k))
    (base_le_moduliField _ _)

theorem closed_label : DefinedOver ⊥ {code a.val} :=
  DefinedOver.singleton (Descent.closed_code a)

end FiniteHilbert.Parameters
