import FiniteHilbert.ShiftedSeparation
import FiniteHilbert.StronglyStable

/-!
# Classification of all relatively closed orbits at fixed Hilbert function

Closed orbits correspond to shifted order ideals of monomials in
exactly h₁ variables. Specializing further to a shifted diagram proves
the converse to the existence of a monomial degeneration.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Monomial

variable {H : HF}

theorem iso_class {a b : Classes H} (f : a.out.val.carrier ≃ₐ[ℂ] b.out.val.carrier) :
    a = b := by
  have he : Quotient.mk (algebraIsomorphism H) a.out =
      Quotient.mk (algebraIsomorphism H) b.out := Quotient.sound ⟨f⟩
  simpa only [Quotient.out_eq] using he

theorem shifted_closed (b : Locus H) (B : Table (embDim H) (lastDegree H) b.val)
    (hb : Shifted B.diagram) : ClosedOrbit (ofLaw b) := by
  apply (closedOrbit_iff _).mpr
  intro a ha
  obtain ⟨c,hc,C,hs⟩ := shifted_below a
  have he := shifted_separation b c B C hb hs (hc.trans ha)
  have hf := quotient_of_locus c C rfl
  rw [he] at hf
  exact le_trans (iso_class ((quotient_of_locus b B rfl).some.symm.trans hf.some)).le hc

def realize (hw : wellFormed H = true) (D : ShiftedDiagrams H) : Closed H :=
  ⟨ofLaw (D.property.1.point hw),shifted_closed _ D.property.1.table
    (by rw [D.property.1.diagram_eq]; exact D.property.2)⟩

theorem realize_quotient (hw : wellFormed H = true) (D : ShiftedDiagrams H) :
    Nonempty ((Poly (embDim H) ⧸ ideal D.val) ≃ₐ[ℂ] (realize hw D).val.out.val.carrier) :=
  D.property.1.quotient hw

theorem realize_injective (hw : wellFormed H = true) : Function.Injective (realize hw) := by
  intro D E he
  have ht := shifted_separation (E.property.1.point hw) (D.property.1.point hw)
    E.property.1.table D.property.1.table (by rw [E.property.1.diagram_eq]; exact E.property.2)
    (by rw [D.property.1.diagram_eq]; exact D.property.2) (congrArg Subtype.val he).le
  rw [D.property.1.diagram_eq,E.property.1.diagram_eq] at ht
  exact Subtype.ext ht

theorem realize_closedDiagram (hw : wellFormed H = true) (a : Closed H) :
    realize hw (closedDiagram H a) = a := by
  apply Subtype.ext
  exact iso_class ((realize_quotient hw _).some.symm.trans (closedDiagram_spec H a).some)

/-- A classification by literal sets of monomials. No residual orbit
relation remains on the combinatorial side. -/
def closedEquiv (hw : wellFormed H = true) : ShiftedDiagrams H ≃ Closed H where
  toFun := realize hw
  invFun := closedDiagram H
  left_inv D := realize_injective hw (realize_closedDiagram hw (realize hw D))
  right_inv := realize_closedDiagram hw

theorem exact_closed (hw : wellFormed H = true) :
    Nat.card (Closed H) = Nat.card (ShiftedDiagrams H) :=
  Nat.card_congr (closedEquiv hw).symm

theorem closed_iff_shifted (a : Classes H) :
    ClosedOrbit a ↔ ∃ D : ShiftedDiagrams H,
      Nonempty ((Poly (embDim H) ⧸ ideal D.val) ≃ₐ[ℂ] a.out.val.carrier) := by
  refine ⟨fun h ↦ ⟨_,closedDiagram_spec H ⟨a,h⟩⟩,?_⟩
  rintro ⟨D,⟨f⟩⟩
  have hw := (rep a).property.1
  have he : a = (realize hw D).val :=
    iso_class (f.symm.trans (realize_quotient hw D).some)
  exact he.symm ▸ (realize hw D).property

theorem shifted_rigidity (hw : wellFormed H = true) (D E : ShiftedDiagrams H) :
    Nonempty ((Poly (embDim H) ⧸ ideal D.val) ≃ₐ[ℂ] (Poly (embDim H) ⧸ ideal E.val)) ↔
      D = E := by
  refine ⟨?_,by rintro rfl; exact ⟨AlgEquiv.refl⟩⟩
  rintro ⟨f⟩
  exact realize_injective hw (Subtype.ext (iso_class
    (((realize_quotient hw D).some.symm.trans f).trans (realize_quotient hw E).some)))

end FiniteHilbert.Monomial
