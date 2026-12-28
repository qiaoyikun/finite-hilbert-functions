import FiniteHilbert.BinaryDegree
import FiniteHilbert.FieldIsomorphism

/-! Complete order classification of the two terminal binary
families, allowing different degrees, base fields, and choices of
intermediate diagrams. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Common
open scoped Classical

variable {d r s : ℕ} {u v : Vec d} {z : ℂ} {J : Finset ℕ}
open Presentation Parameters Descent
variable {H : HF} (D : Diagram H d) {x y : Classes H}
variable {k : Subfield ℂ} {S : Set (Classes H)}
variable {i j : ℕ} {G : HF} {e : ℕ} {T : Set (Classes G)} {L : Subfield ℂ}
variable {D} {E : Diagram G e} (h : FieldVertices D k S) (g : FieldVertices E L T)

include h in
theorem univ_of_small (hd : d ≤ 3) : S = Set.univ := by
  ext x
  obtain ⟨u,rfl⟩ := D.onto x
  exact iff_of_true (h.split (D.split_few k ((distinct_le u).trans hd))) trivial

include h g in
theorem classification (hd : 2 ≤ d) (he : 2 ≤ e) :
    Nonempty (S ≃o T) ↔ d = e ∧ (d ≤ 3 ∨ Nonempty (k ≃ L)) := by
  constructor
  · rintro ⟨q⟩
    obtain rfl := degree_eq h g hd he q
    refine ⟨rfl,or_iff_not_imp_left.mpr fun hn ↦ ?_⟩
    exact (h.classification g (by omega)).mp ⟨q⟩
  rintro ⟨rfl,h'⟩
  rcases h' with h₁ | a
  · rw [univ_of_small h h₁,univ_of_small g h₁]
    obtain ⟨q,_⟩ := (all_vertices D).isomorphic (all_vertices E) (by omega) (Equiv.refl _)
    exact ⟨q⟩
  obtain ⟨q,_⟩ := h.isomorphic g (by omega) a.some
  exact ⟨q⟩

theorem full_classification (D : Diagram H d) (E : Diagram G e) (hd : 2 ≤ d) (he : 2 ≤ e) :
    Nonempty (Classes H ≃o Classes G) ↔ d = e := by
  have h₁ := classification (all_vertices D) (all_vertices E) hd he
  constructor
  · rintro ⟨q⟩
    exact (h₁.mp ⟨OrderIso.Set.univ.trans (q.trans OrderIso.Set.univ.symm)⟩).1
  intro h₂
  obtain ⟨q⟩ := h₁.mpr ⟨h₂,.inr ⟨Equiv.refl _⟩⟩
  exact ⟨OrderIso.Set.univ.symm.trans (q.trans OrderIso.Set.univ)⟩

theorem terminal_orders (hd : 2 ≤ d) (he : 2 ≤ e) :
    Nonempty (Classes (relations d) ≃o Classes (outputs e)) ↔ d = e :=
  full_classification (relationDiagram hd) (outputDiagram he) hd he

theorem model_orders (hd : 2 ≤ d) (he : 2 ≤ e) (k L : Subfield ℂ) :
    Nonempty (models k (relations d) ≃o models L (outputs e)) ↔
      d = e ∧ (d ≤ 3 ∨ Nonempty (k ≃ L)) :=
  classification (relation_vertices hd k) (output_vertices he L) hd he

end FiniteHilbert.BinaryForms.Common
