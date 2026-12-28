import FiniteHilbert.FourSingularClass
import FiniteHilbert.SingularLocus
import FiniteHilbert.AdjoinImage
import FiniteHilbert.PencilOutputs

/-! Which pencils have a common radical, and how to compare them to the essential one. -/
noncomputable section
open HilbertModality HilbertModality.Conics FiniteHilbert.Pencils FiniteHilbert.SymSq
namespace FiniteHilbert.SingularPencil.FourVariables

def extend : Classes [1,3,2] ↪o Classes [1,4,2] :=
  adjoin (by decide) (by decide) (by decide)

def old (i : Fin 8) : Classes [1,4,2] :=
  extend (outputDiagram (Fixed.pencils.enum i))

theorem old_le (i j : Fin 8) :
    old i ≤ old j ↔ Fixed.pencils.enum i ≤ Fixed.pencils.enum j := by
  rw [old,old,OrderEmbedding.le_iff_le,OrderIso.le_iff_le]

theorem old_iff (a : Classes [1,4,2]) :
    (∃ i : Fin 8, a = old i) ↔ activeDim a ≤ 3 := by
  rw [← adjoin_range (n := 3) (by decide) (by decide) (by decide)]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  rintro ⟨c,rfl⟩
  obtain ⟨i,rfl⟩ := outputDiagram.surjective c
  exact ⟨i.idx,rfl⟩

theorem essential_not_le (i : Fin 8) : ¬ point ≤ old i := by
  have h := (old_iff (old i)).mp ⟨i,rfl⟩
  intro he
  have ha := (active_mono he).trans h
  rw [(active_full representative).mpr essential] at ha
  omega

theorem old_test {i : Fin 8} {P : Projection 3 2}
    (hp : law P ∈ orbit (outputDiagram (Fixed.pencils.enum i))) :
    old i ≤ point ↔ Restricts model P := by
  obtain ⟨A,ha⟩ := projection_in_orbit (old i)
  have h := ((adjoin_spec (m := 4) (by decide) (by decide) (by decide)
    (outputDiagram (Fixed.pencils.enum i))).1.any hp ha)
  rw [le_restricts representative ha]
  exact ⟨fun t ↦ t.trans h.backward,fun t ↦ t.trans h.forward⟩

theorem singular_cases (a : Classes [1,4,2]) :
    a ∈ locus 4 ↔ a = point ∨ ∃ i, a = old i := by
  obtain ⟨A,ha⟩ := projection_in_orbit a
  rw [in_locus ha,old_iff]
  constructor
  · intro h
    by_cases hi : activeDim a = 4
    · exact Or.inl ((point_iff a).mpr ⟨A,ha,h,(active_full ha).mp hi⟩)
    have := active_le a
    right
    omega
  rintro (rfl | h)
  · exact singular_of_le representative ha le_rfl singular
  exact singular_of_inactive (fun hi ↦ by
    have := (active_full ha).mpr hi
    omega)

end FiniteHilbert.SingularPencil.FourVariables
