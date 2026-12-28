import FiniteHilbert.SixMinorEqual
import FiniteHilbert.SixMinorKernel
import FiniteHilbert.MinorRegular

/-! Unequal algebra classes on both sides, with the identity on all minor systems. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors Matrix
namespace FiniteHilbert.Segre.Six.MinorExample

def output (s : Bool) : Classes [1,6,2] :=
  ofLaw ⟨law (pair s),SymSq.mem (by decide) (by decide) (onto s)⟩

theorem realized (s : Bool) : law (pair s) ∈ orbit (output s) :=
  law_in_orbit (H := [1,6,2]) ⟨law (pair s),SymSq.mem (by decide) (by decide) (onto s)⟩

theorem singular (s : Bool) : output s ∈ SingularPencil.locus 6 := by
  by_contra hn
  exact (regular_system (realized s)).mpr hn (upper s 6 (by decide))

theorem distinct : output false ≠ output true :=
  fun h ↦ inequivalent ((class_tensor (realized false) (realized true)).mp h)

def relation (s : Bool) : Classes [1,6,19] :=
  dualClass (by decide) (by decide) (by decide) (output s)

theorem dual (s : Bool) : DualPair (output s) (relation s) :=
  SymSq.dual_spec (by decide) (by decide) (by decide) (output s)

theorem dual_distinct : relation false ≠ relation true :=
  fun h ↦ distinct ((dual false).symm.unique (h.symm ▸ (dual true).symm))

theorem counterexample :
    (∀ s, output s ∈ SingularPencil.locus 6) ∧
    (∀ k, system (pair false) k = system (pair true) k) ∧
    Simultaneous (pair false) (pair true) ∧
    output false ≠ output true ∧ relation false ≠ relation true :=
  ⟨singular,equal,shared,distinct,dual_distinct⟩

end FiniteHilbert.Segre.Six.MinorExample
