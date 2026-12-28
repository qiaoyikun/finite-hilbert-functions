import FiniteHilbert.TerminalForms

/-!
# Homogeneous forms in any degree

Use the multiset description of the exponents also used for monomial ideals.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial
namespace FiniteHilbert.Terminal.Flow

variable {n d r : ℕ}

abbrev Forms (n d : ℕ) := ↥(homogeneousSubmodule (Fin n) ℂ d)

abbrev Exponents (n d : ℕ) := {e : Fin n →₀ ℕ | e.degree = d}

def multisetEquiv (n d : ℕ) : _root_.Sym (Fin n) d ≃ ↥(Exponents n d) :=
  _root_.Sym.equivNatSum (Fin n) d

theorem forms_size (n d : ℕ) :
    FiniteDimensional ℂ (Forms n d) ∧ finrank ℂ (Forms n d) = monomialCount n d := by
  letI := Fintype.ofEquiv _ (multisetEquiv n d)
  unfold Forms
  rw [homogeneousSubmodule_eq_finsupp_supported]
  let e := Finsupp.supportedEquivFinsupp (M := ℂ) (R := ℂ) (Exponents n d)
  refine ⟨e.symm.finiteDimensional,?_⟩
  change finrank ℂ (Finsupp.supported ℂ ℂ (Exponents n d)) = _
  rw [e.finrank_eq,Module.finrank_finsupp_self,← Fintype.card_congr (multisetEquiv n d),
    _root_.Sym.card_sym_eq_choose,Fintype.card_fin]
  rfl

instance (n d : ℕ) : FiniteDimensional ℂ (Forms n d) := (forms_size n d).1

theorem vector_size (n d r : ℕ) :
    finrank ℂ (Fin r → Forms n d) = r * monomialCount n d := by
  simp [Module.finrank_pi_fintype,(forms_size n d).2]

def timesLinear {L : Poly n} (hl : L.IsHomogeneous 1) (d r : ℕ) :
    (Fin r → Forms n d) →ₗ[ℂ] (Fin r → Forms n (d+1)) where
  toFun f i := ⟨(f i).val * L, (mem_homogeneousSubmodule d _).mp (f i).property |>.mul hl⟩
  map_add' _ _ := funext fun _ ↦ Subtype.ext (add_mul _ _ _)
  map_smul' _ _ := funext fun _ ↦ Subtype.ext (smul_mul_assoc _ _ _)

theorem timesLinear_injective {L : Poly n} (hl : L.IsHomogeneous 1) (hn : L ≠ 0) (d r : ℕ) :
    Function.Injective (timesLinear hl d r) := by
  intro f g h
  exact funext fun i ↦ Subtype.ext (mul_right_cancel₀ hn (congrArg Subtype.val (congrFun h i)))

end FiniteHilbert.Terminal.Flow
