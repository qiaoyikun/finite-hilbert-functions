import FiniteHilbert.AlgebraicConjugates
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable

/-! Transitive finite sets of points from monic irreducible polynomials. -/
noncomputable section
namespace FiniteHilbert.Parameters
open Polynomial
open scoped Classical
variable {ι κ : Type} {k : Subfield ℂ} {x y : ι → ℂ} {w : ι → κ}

/-- Existence of a simple extension of a specified positive degree. -/
def HasDegree (k : Subfield ℂ) (n : ℕ) : Prop :=
  ∃ p : Polynomial k, p.Monic ∧ Irreducible p ∧ p.natDegree = n

structure Nodes (k : Subfield ℂ) (x : ι → ℂ) : Prop where
  injective : Function.Injective x
  stable : ∀ σ, Fixes k ∅ σ → ∀ i, ∃ j, σ (x i) = x j
  transitive : ∀ i j, ∃ σ, Fixes k ∅ σ ∧ σ (x i) = x j

theorem has_nodes (ι : Type) [Fintype ι] (hk : 0 < Fintype.card ι → HasDegree k (Fintype.card ι)) :
    ∃ x : ι → ℂ, Nodes k x := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    exact ⟨fun _ ↦ 0,fun i ↦ isEmptyElim i,fun _ _ i ↦ isEmptyElim i,fun i ↦ isEmptyElim i⟩
  | inr h =>
    obtain ⟨p,hp,hir,hn⟩ := hk Fintype.card_pos
    have hc : Fintype.card (p.rootSet ℂ) = Fintype.card ι :=
      (card_rootSet_eq_natDegree hir.separable (IsAlgClosed.splits_codomain p)).trans hn
    let e := Fintype.equivOfCardEq hc.symm
    let x := fun i ↦ (e i).val
    have he (i) : aeval (x i) p = 0 := (mem_rootSet_of_ne hir.ne_zero).mp (e i).property
    have hm (i) : p = minpoly k (x i) := minpoly.eq_of_irreducible_of_monic hir (he i) hp
    refine ⟨x,Subtype.val_injective.comp e.injective,?_,?_⟩
    · intro σ hσ i
      let f : ℂ →ₐ[k] ℂ := ⟨σ.toRingHom,fun z ↦ hσ.1 _ z.property⟩
      have hr : f (x i) ∈ p.rootSet ℂ := by
        rw [mem_rootSet_of_ne hir.ne_zero,aeval_algHom_apply,he,map_zero]
      obtain ⟨j,hj⟩ := e.surjective ⟨_,hr⟩
      exact ⟨j,(congrArg Subtype.val hj).symm⟩
    intro i j
    have ha : IsIntegral k (x i) := ⟨p,hp,he i⟩
    exact (minpoly_eq_iff_conjugate ha.isAlgebraic).mp ((hm i).symm.trans (hm j))

end FiniteHilbert.Parameters
