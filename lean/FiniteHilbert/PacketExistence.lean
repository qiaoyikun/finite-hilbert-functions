import FiniteHilbert.ModelTable
import FiniteHilbert.BinarySplitInput

/-! The canonical table for an arbitrary support in the affine chart. -/
noncomputable section
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
open HilbertModality hiding X
namespace FiniteHilbert.Moments
open Parameters Descent
variable {d t m : ℕ} {u : Vec d} {i j : Fin d} {z : ℂ} {k L : Subfield ℂ}

theorem first_table (hd : 2 ≤ d) (u : Vec d) :
    ∃ t, First u t ∧ ModelTable hd ((relationDiagram hd).map u)
      ((outputDiagram hd).map u) (packet u t) := by
  obtain ⟨hr,ho⟩ := split_vertices hd (RingHom.id ℂ) u
  have he := monic_model hd (RingHom.id ℂ) (splitParameters u)
  rw [hr,ho] at he
  obtain ⟨v,t,hv,_,hf,ht⟩ := he.first
  have hv' : (relationDiagram hd).map u = (relationDiagram hd).map v := hv
  refine ⟨t,?_,?_⟩
  · simp only [First,Separates,signals_invariant _ hv']
    exact ht
  rw [packet_invariant _ hv' t,← hf]
  exact he

theorem First.table (h : First u t) (hd : 2 ≤ d) :
    ModelTable hd ((relationDiagram hd).map u) ((outputDiagram hd).map u) (packet u t) := by
  obtain ⟨b,hb,he⟩ := first_table hd u
  exact first_unique hb h ▸ he

theorem First.over (h : First u t) (hd : 2 ≤ d) (k : Subfield ℂ) :
    entries (packet u t) ⊆ (moduliField k ((relationDiagram hd).map u) : Set ℂ) :=
  (h.table hd).over k

end FiniteHilbert.Moments
