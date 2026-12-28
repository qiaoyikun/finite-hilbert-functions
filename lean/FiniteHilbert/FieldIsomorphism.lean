import FiniteHilbert.ProfileFibres

/-! Over fields of the same cardinality all the intermediate binary
diagrams agree as orders with support profiles and presentation
dimensions. Conversely for d ≥ 4 the order determines that cardinal. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical
open Presentation

variable {H : HF} {d : ℕ} {u v w : Vec d} {x y z : Classes H}
open Parameters Descent
variable {k : Subfield ℂ}
variable {K : HF} {D : Diagram H d} {E : Diagram K d}
variable {S : Set (Classes H)} {T : Set (Classes K)} {L : Subfield ℂ}

theorem FieldVertices.isomorphic (h : FieldVertices D k S) (g : FieldVertices E L T)
    (hd : 0 < d) (fields : k ≃ L) :
    ∃ e : S ≃o T, (∀ a, D.key a.val = E.key (e a).val) ∧
      (∀ a, fiberDimension (e a).val = fiberDimension a.val) ∧
      ∀ a b, Arrow (e a).val (e b).val ↔ Arrow a.val b.val := by
  obtain ⟨e,he⟩ := h.biject g fields
  let f : S ≃o T := {
    toEquiv := e
    map_rel_iff' := by
      intro a b
      have ht : a < b ↔ e a < e b := key_strict hd (he a) (he b)
      rw [le_iff_lt_or_eq,le_iff_lt_or_eq,← ht,e.injective.eq_iff] }
  refine ⟨f,he,fun a ↦ (key_dimension (he a)).symm,?_⟩
  intro a b
  rw [← E.induced_arrow hd g.split,← D.induced_arrow hd h.split]
  exact apply_covBy_apply_iff f

theorem FieldVertices.classification (h : FieldVertices D k S) (g : FieldVertices E L T)
    (hd : 4 ≤ d) : Nonempty (S ≃o T) ↔ Nonempty (k ≃ L) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨p⟩ := D.diagram_card h.split h.algebraic hd
    obtain ⟨q⟩ := E.diagram_card g.split g.algebraic hd
    exact ⟨p.symm.trans (e.toEquiv.trans q)⟩
  rintro ⟨fields⟩
  obtain ⟨e,_⟩ := h.isomorphic g (by omega) fields
  exact ⟨e⟩

theorem FieldVertices.same_diagram {T : Set (Classes H)}
    (h : FieldVertices D k S) (g : FieldVertices D k T) (hd : 0 < d) :
    ∃ e : S ≃o T, (∀ a, D.key a.val = D.key (e a).val) ∧
      (∀ a, orbitDimension (e a).val = orbitDimension a.val) ∧
      ∀ a b, Arrow (e a).val (e b).val ↔ Arrow a.val b.val := by
  obtain ⟨e,he,hf,ha⟩ := h.isomorphic g hd (Equiv.refl _)
  refine ⟨e,he,?_,ha⟩
  intro a
  rw [orbit_shift,orbit_shift,hf]

end FiniteHilbert.BinaryForms
