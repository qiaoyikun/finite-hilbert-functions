import FiniteHilbert.ExceptionalPairs
import FiniteHilbert.ClosedTargets

/-!
# Generic comparisons between two fibres of a scalar parameter

One symmetric equation cuts out a set containing all failures of
the comparison. The same rational formulas apply at both coordinates.
-/

noncomputable section
open HilbertModality MvPolynomial FiniteHilbert.Diagrams

theorem FiniteHilbert.Parameters.Generically.reindex {ι κ : Type} {k : Subfield ℂ}
    {P : (ι → ℂ) → Prop} (h : Generically k P) {f : ι → κ} (hf : Function.Injective f) :
    Generically k (fun z ↦ P (z ∘ f)) := by
  obtain ⟨g,hg,h⟩ := h
  exact ⟨rename f g,((rename_injective f hf).ne hg).trans_eq (map_zero _),
    fun z hz ↦ h _ fun he ↦ hz ((aeval_rename f z g).trans he)⟩

namespace FiniteHilbert.Parameters.LinearParameters

open Plane

variable {H : HF} (p : LinearParameters H 1)

abbrev atValue (x : ℂ) := p.fibre (fun _ ↦ x)

abbrev pairFamily := p.named (fun (j : Bool) (_ : Fin 1) ↦ j)

abbrev two (x y : ℂ) := p.pairFamily.parts (pair x y)

/-- Polynomial and sample pair. The comparison includes every
closed class and both directions between the two fibres. -/
structure PairRule (p : LinearParameters H 1) where
  g : MvPolynomial Bool (⊥ : Subfield ℂ)
  good : Good g
  a : ℕ
  b : ℕ
  sample : 0 < a ∧ 0 < b ∧ a ≠ b ∧ value g a b ≠ 0
  formulas : Formulas H 1
  applies : ∀ x ∉ exceptional g, p.Applies formulas (fun _ ↦ x)
  compares : ∀ x y, value g x y ≠ 0 → Nonempty (Labelled (p.two a b) (p.two x y))

theorem pair_rule : Nonempty (PairRule p) := by
  obtain ⟨F,hf⟩ := p.formulas
  obtain ⟨_,_,hd⟩ := p.pairFamily.generic
  have hx := hf.reindex (f := fun _ ↦ false) (Function.injective_of_subsingleton _)
  obtain ⟨g,hg,h⟩ := Plane.choose (hd.and hx)
  obtain ⟨a,b,ha,hb,hn,hab⟩ := hg.sample
  obtain ⟨e⟩ := (h a b hab).1
  refine ⟨g,hg,a,b,⟨ha,hb,hn,hab⟩,F,?_,?_⟩
  · intro x hu
    obtain ⟨y,hy⟩ := not_forall.mp hu
    exact (h x y hy).2
  intro x y hxy
  obtain ⟨f⟩ := (h x y hxy).1
  exact ⟨e.symm.trans f⟩

variable {p} {x y u v : ℂ}

theorem PairRule.compare (R : PairRule p) (hxy : value R.g x y ≠ 0)
    (huv : value R.g u v ≠ 0) :
    Nonempty (Labelled (p.two x y) (p.two u v)) := by
  obtain ⟨e⟩ := R.compares _ _ hxy
  obtain ⟨f⟩ := R.compares _ _ huv
  exact ⟨e.symm.trans f⟩

theorem PairRule.bounded_exception (R : PairRule p) :
    ∃ N : ℕ, (exceptional R.g).Finite ∧ (exceptional R.g).ncard ≤ N ∧
      (∀ x ∈ exceptional R.g, IsAlgebraic (⊥ : Subfield ℂ) x) ∧
      ∀ x ∉ exceptional R.g, (partners R.g x).Finite ∧ (partners R.g x).ncard ≤ N ∧
        ∀ y ∈ partners R.g x, IsAlgebraic (IntermediateField.adjoin (⊥ : Subfield ℂ) {x}) y := by
  obtain ⟨N,he,h⟩ := R.good.uniform
  exact ⟨N,R.good.finite,he,fun _ ↦ R.good.algebraic,fun x hx ↦
    ⟨partners_finite hx,h x hx,fun _ ↦ partner_algebraic hx⟩⟩

end FiniteHilbert.Parameters.LinearParameters
