import FiniteHilbert.PencilCyclic

/-! A Galois insertion for regular pencils and the full lower ideals of cyclic pencils. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Four

open scoped Classical

def liftQuartic : TerminalQuartic.Vertex →o RegularClasses 4 where
  toFun v := ⟨cyclic v,(hasDet_cyclic v).regular⟩
  monotone' _ _ h := cyclic_mono h

@[simp] theorem determinant_lift (v : TerminalQuartic.Vertex) : determinant (liftQuartic v) = v :=
  (determinant_spec _).unique (hasDet_cyclic v)

theorem connection : GaloisConnection determinant liftQuartic := by
  intro a v
  constructor
  · intro h
    exact (determinant_spec a).greatest.trans (cyclic_mono h)
  intro h
  exact (determinant_spec _).mono (hasDet_cyclic v) h

def insertion : GaloisInsertion determinant liftQuartic :=
  connection.toGaloisInsertion (fun v ↦ (determinant_lift v).ge)

theorem singular_below {x : Classes [1,4,2]} (h : x ∈ SingularPencil.locus 4)
    (v : TerminalQuartic.Vertex) : x ≤ cyclic v := by
  obtain ⟨i,rfl⟩ := (singular_iff _).mp h
  have h0 : TerminalQuartic.Vertex.pure ≤ v := Or.inr (Or.inl rfl)
  refine le_trans ?_ (cyclic_mono h0)
  change singularPoint i ≤ discrete 4
  rw [← fixed_sing,← fixed_reg,fixed_iff]
  exact (by decide : ∀ j, Under (sing j) (reg 4)) i

theorem cyclic_iff (x : Classes [1,4,2]) (v : TerminalQuartic.Vertex) :
    x ≤ cyclic v ↔ x ∈ SingularPencil.locus 4 ∨ ∃ w, HasDet x w ∧ w ≤ v := by
  constructor
  · intro h
    by_cases hx : x ∈ SingularPencil.locus 4
    · exact Or.inl hx
    let a : RegularClasses 4 := ⟨x,hx⟩
    exact Or.inr ⟨_,determinant_spec a,(connection a v).mpr h⟩
  rintro (h | ⟨w,h,hw⟩)
  · exact singular_below h v
  exact h.greatest.trans (cyclic_mono hw)

end FiniteHilbert.Segre.Four
