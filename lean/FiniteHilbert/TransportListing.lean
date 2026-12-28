import FiniteHilbert.Graph

/-! Transport a verified listing along any order isomorphism without changing the printed table. -/
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Calculator
variable {A : Type*} {B : Type*} [PartialOrder A] [PartialOrder B] {g : Table}

structure TableModel (A : Type*) [PartialOrder A] (g : Table) where
  P : Type
  [order : PartialOrder P]
  [finite : Finite P]
  rows : Listing P
  iso : P ≃o A
  table : rows.table = g

attribute [instance] TableModel.order TableModel.finite

def Listed (A : Type*) [PartialOrder A] (g : Table) := Nonempty (TableModel A g)

theorem listed_by {P : Type} [PartialOrder P] [Finite P] (D : Listing P)
    (e : P ≃o A) (he : D.table = g) : Listed A g :=
  ⟨⟨P,D,e,he⟩⟩

theorem Listed.move (h : Listed A g) (e : A ≃o B) : Listed B g := by
  obtain ⟨D⟩ := h
  exact listed_by D.rows (D.iso.trans e) D.table

end FiniteHilbert.Segre.Kronecker
