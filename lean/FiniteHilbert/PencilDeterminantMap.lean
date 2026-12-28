import FiniteHilbert.PencilOrderTest

/-! The determinant on regular quaternary classes, with no choice of a pencil basis. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Four

open scoped Classical

variable {x y : Classes [1,4,2]} {v w : TerminalQuartic.Vertex}

def HasDet (x : Classes [1,4,2]) (v : TerminalQuartic.Vertex) :=
  ∃ (L : Blocks ℂ) (u : Vec 4), Represents L x ∧ Roots L u ∧
    quartic.map u = TerminalQuartic.diagram v

theorem HasDet.regular (h : HasDet x v) : x ∉ SingularPencil.locus 4 := by
  obtain ⟨_,_,hx,_,_⟩ := h
  exact hx.regular

theorem HasDet.mono (hx : HasDet x v) (hy : HasDet y w) (h : x ≤ y) : v ≤ w := by
  obtain ⟨_,_,hx,hu,he⟩ := hx
  obtain ⟨_,_,hy,ht,hf⟩ := hy
  apply TerminalQuartic.diagram.le_iff_le.mp
  rw [← he,← hf]
  exact roots_le quartic hy hx ht hu (by decide) h

theorem HasDet.unique (h : HasDet x v) (k : HasDet x w) : v = w :=
  le_antisymm (h.mono k le_rfl) (k.mono h le_rfl)

theorem hasDet_discrete (i : Fin 12) : HasDet (discrete i) (quarticType (kind i)) :=
  ⟨_,_,table_represents i,table_roots i,quartic_values _⟩

theorem hasDet_generic (t : Parameter) : HasDet (generic t) (.regular t.val) :=
  ⟨_,_,simple_represents (roots_of_parameter t).choose_spec.1,
    singles_roots _,(roots_of_parameter t).choose_spec.2⟩

theorem hasDet (a : RegularClasses 4) : ∃ v, HasDet a.val v := by
  rcases (regular_classes a.val).mp a.property with ⟨i,hi⟩|⟨t,ht⟩
  · exact ⟨_,hi.symm ▸ hasDet_discrete i⟩
  exact ⟨_,ht.symm ▸ hasDet_generic t⟩

def determinant : RegularClasses 4 →o TerminalQuartic.Vertex where
  toFun a := (hasDet a).choose
  monotone' _ _ h := (hasDet _).choose_spec.mono (hasDet _).choose_spec h

theorem determinant_spec (a : RegularClasses 4) : HasDet a.val (determinant a) :=
  (hasDet a).choose_spec

end FiniteHilbert.Segre.Four
