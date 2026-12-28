import FiniteHilbert.OrderFibres

/-! Odd families give a field of definition. An even family gives a
common extension of degree at most two for the two unmarked algebras. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical

variable {d : ℕ} {u v w : Vec d} {i j : Fin d} {σ : ℂ ≃+* ℂ}
variable {s t : Index d → ℂ}
variable {k L : Subfield ℂ} {hd : 2 ≤ d}
open Parameters
variable {B : Finset (Vec (d+1))} {q r : ℕ}

open Descent

variable (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
include hL

theorem Family.auxiliary (h : Family L u B) (hq : q = 1 ∨ q = 2)
    (he : B.card = q + 2*r) :
    ∃ x : ℂ, ∃ V : Finset (Vec (d+1)), V.card ≤ q ∧
      conjugates L (external u x) ⊆ V := by
  by_cases hr : 0 < r
  · obtain ⟨f,ha⟩ := apart_layout (layout he) hq hr
    obtain ⟨R,ha'⟩ := auxiliary_exists (orbit hL) h ha (by omega) (exceptions u)
    obtain ⟨x,hx⟩ := R.nonempty
    exact ⟨x,_,R.card ha',R.conjugates_subset hL hx⟩
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  obtain ⟨i,rfl⟩ := h.occurs z hz
  refine ⟨u i,B,by omega,?_⟩
  rintro _ ⟨σ,hs,rfl⟩
  exact h.stable σ hs _ hz

theorem Family.odd (h : Family L u B) (ho : Odd B.card) :
    HasForm L ((relationDiagram hd).map u) ∧ HasForm L ((outputDiagram hd).map u) := by
  obtain ⟨r,hr⟩ := ho
  obtain ⟨x,V,hV,hx⟩ := h.auxiliary hL (Or.inl rfl) (r := r) (by omega)
  apply Marked.models_at hd u x L
  rintro _ ⟨i,rfl⟩
  apply fixed_iff_mem.mp
  intro σ hs
  exact congrFun (Finset.card_le_one_iff.mp hV (hx ⟨σ,hs,rfl⟩) (hx (mem_conjugates L _))) i

theorem Family.quadratic (h : Family L u B) (hn : B.Nonempty) :
    ∃ E : IntermediateField L ℂ, FiniteDimensional L E ∧ Module.finrank L E ≤ 2 ∧
      HasForm E ((relationDiagram hd).map u) ∧ HasForm E ((outputDiagram hd).map u) := by
  have hp := Finset.card_pos.mpr hn
  obtain ⟨q,r,hq,he⟩ : ∃ q r, (q = 1 ∨ q = 2) ∧ B.card = q + 2*r :=
    ⟨1 + (B.card-1)%2,(B.card-1)/2,by omega,by omega⟩
  obtain ⟨x,V,hV,hx⟩ := h.auxiliary hL hq he
  have hf := V.finite_toSet.subset hx
  let E := IntermediateField.adjoin L (Set.range (external u x))
  refine ⟨E,conjugates_finite_extension hf,?_,Marked.models_at hd u x E.toSubfield
    (IntermediateField.subset_adjoin L _)⟩
  rw [conjugates_degree hf]
  apply (Set.ncard_le_ncard hx V.finite_toSet).trans
  simpa using (show V.card ≤ 2 by omega)

end FiniteHilbert.BinaryForms.Ordered
