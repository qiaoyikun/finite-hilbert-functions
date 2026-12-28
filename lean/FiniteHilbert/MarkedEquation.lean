import FiniteHilbert.FixedEquation
import FiniteHilbert.MarkedResolvent

/-! A single scalar suffices for a marked model. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms.Marked

variable {d : ℕ} {u v : Vec d} {a b : ℂ} {p q : ℂ[X]}

open FiniteHilbert.Parameters FiniteHilbert.Descent
variable (hd : 2 ≤ d) (k : Subfield ℂ) {P : ℕ → Prop} {i : Fin d}

def equation (u : Vec d) (P : ℕ → Prop) : ℂ[X] :=
  Codes.equation (vectors u P).finite_toSet

def read (u : Vec d) (P : ℕ → Prop) (t : ℂ) : Vec (d+1) :=
  Codes.recover (vectors u P).finite_toSet t

theorem equation_spec (u : Vec d) (P : ℕ → Prop) :
    (equation u P).Monic ∧ (equation u P).Separable ∧
      (equation u P).natDegree = (vectors u P).card ∧
      Codes.first (vectors u P).finite_toSet ≤ (vectors u P).card ^ 2 * d :=
  ⟨Codes.equation_monic _,Codes.equation_separable _,
    by simpa using Codes.equation_degree (vectors u P).finite_toSet,
    by simpa using Codes.first_bound (vectors u P).finite_toSet⟩

theorem equation_over (u : Vec d) (P : ℕ → Prop) :
    let M := moduliField k ((relationDiagram hd).map u)
    equation u P ∈ Polynomial.lifts M.subtype ∧
      ∀ j, Codes.interpolant (vectors u P).finite_toSet j ∈ Polynomial.lifts M.subtype := by
  apply Codes.fixed_eqn
  intro σ hσ
  rw [← vectors_map]
  apply invariant (relationDiagram hd)
  rw [← twist σ hd]
  exact (fixes_moduliField.mp hσ).2

theorem read_mem {t : ℂ} (h : (equation u P).eval t = 0) :
    read u P t ∈ vectors u P :=
  (Codes.recover_root (vectors u P).finite_toSet h).1

theorem adjoin (t : ℂ) (ht : (equation u P).eval t = 0) :
    let M := moduliField k ((relationDiagram hd).map u)
    IntermediateField.adjoin M {t} = IntermediateField.adjoin M (Set.range (read u P t)) := by
  apply Codes.adjoin_root_eq _ ht
  obtain ⟨j,hj,he⟩ := mem_vectors.mp (read_mem ht)
  change conjugates _ (read u P t) ⊆ _
  rw [← he]
  exact conjugates_subset hd k hj



theorem root_iff {L : Subfield ℂ} (hl : moduliField k ((relationDiagram hd).map u) ≤ L) :
    (∃ t ∈ L, (equation u P).eval t = 0) ↔
      ∃ x ∈ vectors u P, Set.range x ⊆ L := by
  let M := moduliField k ((relationDiagram hd).map u)
  have hb : Set.range (algebraMap M ℂ) ⊆ L := by
    rintro _ ⟨x,rfl⟩
    exact hl x.property
  constructor
  · rintro ⟨t,hL,ht⟩
    refine ⟨_,read_mem ht,?_⟩
    have he := IntermediateField.adjoin_le_subfield M {t} hb (Set.singleton_subset_iff.mpr hL)
    rw [adjoin hd k t ht] at he
    exact (IntermediateField.subset_adjoin _ _).trans he
  rintro ⟨x,hx,hL⟩
  refine ⟨Codes.linear (Codes.first (vectors u P).finite_toSet) x,?_,
    (Codes.equation_roots _ _).mpr ⟨x,hx,rfl⟩⟩
  rw [Codes.linear_eq]
  exact L.sum_mem (fun j _ ↦ L.mul_mem (hL (Set.mem_range_self j)) (L.pow_mem (natCast_mem L _) _))

theorem root_model {L : Subfield ℂ} (hl : moduliField k ((relationDiagram hd).map u) ≤ L)
    {t : ℂ} (hL : t ∈ L) (ht : (equation u P).eval t = 0) :
    HasForm L ((relationDiagram hd).map u) ∧ HasForm L ((outputDiagram hd).map u) := by
  obtain ⟨x,hx,h⟩ := (root_iff hd k hl).mp ⟨t,hL,ht⟩
  obtain ⟨j,_,rfl⟩ := mem_vectors.mp hx
  exact models hd u j L h

theorem root_extension {t : ℂ} (ht : (equation u P).eval t = 0) :
    let M := moduliField k ((relationDiagram hd).map u)
    let E := IntermediateField.adjoin M {t}
    FiniteDimensional M E ∧ Module.finrank M E ≤ (equation u P).natDegree ∧
      HasForm E ((relationDiagram hd).map u) ∧ HasForm E ((outputDiagram hd).map u) := by
  obtain ⟨j,hj,he⟩ := mem_vectors.mp (read_mem ht)
  dsimp only
  rw [adjoin hd k t ht,← he,(equation_spec u P).2.2.1]
  exact extension hd k hj

end FiniteHilbert.BinaryForms.Marked
