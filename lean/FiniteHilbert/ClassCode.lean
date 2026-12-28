import FiniteHilbert.ClassPolynomial

/-!
# A finite coordinate list for the polynomial invariant
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {H : HF} {a b : Classes H}

abbrev Box (d : ℕ) :=
  Fin ((lawSection d).bound + 1) × Fin ((lawSection d).bound * d^3 + 1)

/-- The coefficients ordered first by the outer degree. -/
def code (a : Classes H) (i : Box (radicalDim H)) :=
  ((classPolynomial a).coeff i.1.val).coeff i.2.val

theorem code_injective : Function.Injective (code (H := H)) := by
  intro x y h
  apply classPolynomial_injective
  apply Polynomial.ext
  intro i
  by_cases hi : i ≤ (lawSection (radicalDim H)).bound
  · apply Polynomial.ext
    intro j
    by_cases hj : j ≤ (lawSection (radicalDim H)).bound * (radicalDim H)^3
    · exact congrFun h (⟨i,Nat.lt_succ_of_le hi⟩,⟨j,Nat.lt_succ_of_le hj⟩)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((entry_degree x i).trans_lt (lt_of_not_ge hj)),
      Polynomial.coeff_eq_zero_of_natDegree_lt ((entry_degree y i).trans_lt (lt_of_not_ge hj))]
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((degree_bounds x).2.trans_lt (lt_of_not_ge hi)),
    Polynomial.coeff_eq_zero_of_natDegree_lt ((degree_bounds y).2.trans_lt (lt_of_not_ge hi))]

theorem code_twist (σ : ℂ ≃+* ℂ) (a : Classes H) :
    code (twistOrder σ H a) = σ ∘ code a := by
  funext i
  rw [code,classPolynomial_twist,Polynomial.coeff_map]
  exact Polynomial.coeff_map σ.toRingHom _

theorem code_fixed (σ : ℂ ≃+* ℂ) (a : Classes H) :
    twistOrder σ H a = a ↔ ∀ z ∈ Set.range (code a), σ z = z := by
  rw [← code_injective.eq_iff,code_twist]
  exact ⟨fun h _ ⟨i,hi⟩ ↦ hi ▸ congrFun h i,fun h ↦ funext fun i ↦ h _ (Set.mem_range_self i)⟩

end FiniteHilbert.Parameters
