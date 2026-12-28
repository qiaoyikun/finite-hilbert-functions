import FiniteHilbert.RationalValues
import FiniteHilbert.ConstructibleDescent
import HilbertModality.FiberDimension

/-!
# Rational tests and projection over the field of coefficients
-/

noncomputable section
open HilbertModality MvPolynomial
namespace FiniteHilbert.Parameters

variable {ι κ : Type} [Fintype ι] [Fintype κ] {k : Subfield ℂ}
  {R : Fibers.Relation ι κ}

theorem DefinedOver.iInter {J : Type} [Finite J] {S : J → Set (ι → ℂ)}
    (h : ∀ j, DefinedOver k (S j)) : DefinedOver k (⋂ j, S j) := by
  apply Stable.defined _ (constructible_iInter fun j ↦ (h j).constructible)
  exact fun σ hσ x hx ↦ Set.mem_iInter.mpr fun j ↦
    (h j).stable σ hσ x (Set.mem_iInter.mp hx j)

theorem DefinedOver.project {S : Set (ι ⊕ κ → ℂ)} (h : DefinedOver k S) :
    DefinedOver k {x | ∃ y, Sum.elim x y ∈ S} := by
  apply Stable.defined _ h.constructible.project
  rintro σ hσ x ⟨y,hy⟩
  refine ⟨σ ∘ y,?_⟩
  rw [show Sum.elim (σ ∘ x) (σ ∘ y) = σ ∘ Sum.elim x y by
    funext i; cases i <;> rfl]
  exact h.stable σ hσ _ hy

theorem Ratios.matches_defined (f : Ratios k ι κ) :
    DefinedOver k (Fibers.graph fun x ↦ {y | f.Matches x y}) := by
  let P (j : κ) := rename (Sum.inl : ι → ι ⊕ κ) (f j).1
  let Q (j : κ) := rename (Sum.inl : ι → ι ⊕ κ) (f j).2
  have h (j : κ) := (DefinedOver.eqn (Q j)).compl.inter
    (DefinedOver.eqn (P j - X (Sum.inr j) * Q j))
  convert DefinedOver.iInter h using 1
  ext z
  simp only [Fibers.graph,Set.mem_setOf_eq,matches_iff,Set.mem_iInter,Set.mem_inter_iff,
    Set.mem_compl_iff,P,Q,map_sub,map_mul,aeval_rename,aeval_X,sub_eq_zero,Function.comp_apply]

def Ratios.domain (f : Ratios k ι κ) (R : Fibers.Relation ι κ) :=
  {x | ∃ y ∈ R x, f.Matches x y}

theorem Ratios.domain_defined (f : Ratios k ι κ) (h : DefinedOver k (Fibers.graph R)) :
    DefinedOver k (f.domain R) :=
  (h.inter f.matches_defined).project

end FiniteHilbert.Parameters
