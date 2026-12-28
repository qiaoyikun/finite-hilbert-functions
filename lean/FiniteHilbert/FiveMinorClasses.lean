import FiniteHilbert.FiveMinorConflict
import FiniteHilbert.MinorRegular

/-! Realizations of the counterexample as regular algebras and as their duals. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors Matrix
namespace FiniteHilbert.Segre.Five.MinorExample

def output (s : Bool) : Classes [1,5,2] :=
  ofLaw ⟨law (pair s),SymSq.mem (by decide) (by decide) (onto s)⟩

theorem realized (s : Bool) : law (pair s) ∈ orbit (output s) :=
  law_in_orbit (H := [1,5,2]) ⟨law (pair s),SymSq.mem (by decide) (by decide) (onto s)⟩

theorem regular (s : Bool) : output s ∉ SingularPencil.locus 5 := by
  rw [← determinant_zero (realized s)]
  intro he
  have h := congrFun he (point 1 1)
  cases s <;> simp [left_top,right_top,mon_point] at h

theorem distinct : output false ≠ output true :=
  fun h ↦ inequivalent ((class_tensor (realized false) (realized true)).mp h)

def relation (s : Bool) : Classes [1,5,13] :=
  dualClass (by decide) (by decide) (by decide) (output s)

theorem dual (s : Bool) : DualPair (output s) (relation s) :=
  SymSq.dual_spec (by decide) (by decide) (by decide) (output s)

theorem dual_distinct : relation false ≠ relation true :=
  fun h ↦ distinct ((dual false).symm.unique (h.symm ▸ (dual true).symm))

theorem counterexample :
    (∀ s, output s ∉ SingularPencil.locus 5) ∧
    (∀ k, Minors.Projective (pair false) (pair true) k) ∧
    ¬ Simultaneous (pair false) (pair true) ∧
    output false ≠ output true ∧ relation false ≠ relation true :=
  ⟨regular,separate,incompatible,distinct,dual_distinct⟩

end FiniteHilbert.Segre.Five.MinorExample
