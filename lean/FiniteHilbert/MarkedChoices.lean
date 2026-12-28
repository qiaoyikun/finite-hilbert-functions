import FiniteHilbert.MarkedFibre
import FiniteHilbert.MarkedCounting

/-! The fibre consists of eligible marks up to projective symmetry. -/
noncomputable section
open HilbertModality hiding X
open Polynomial
namespace FiniteHilbert.BinaryForms.Marked

variable {d n e r l j : ℕ} {u : Vec r} {v : Vec d} {a : ℂ}

open FiniteHilbert.LongScalar
variable {H : HF} (D : Diagram H d) (he : n+2 < e)

variable (hn : n < d)

abbrev Fibre (D : Diagram H d) (he : n+2 < e) (hn : n < d) (v : Vec d) :=
  {x : Punctured he // forget D he hn x = D.map v}

def choices (n : ℕ) (v : Vec d) := vectors v (fun m ↦ d-n ≤ m)

variable {D he hn}

theorem choose_index (x : Fibre D he hn v) :
    ∃ i, Eligible n v i ∧ x.val.val = chart he v i :=
  ((graph D he hn _ _).mp x.property).over

theorem vector_index (z : ↥(choices n v)) :
    ∃ i, Eligible n v i ∧ vector v i = z.val :=
  mem_vectors.mp z.property

def identify (x : Fibre D he hn v) : ↥(choices n v) :=
  ⟨vector v (choose_index x).choose, mem_vectors.mpr
    ⟨_,(choose_index x).choose_spec.1,rfl⟩⟩

variable (D he hn)

def fibreEquiv (v : Vec d) : Fibre D he hn v ≃ ↥(choices n v) := by
  apply Equiv.ofBijective identify
  constructor
  · intro x y h
    apply Subtype.ext
    apply Subtype.ext
    have hx := (choose_index x).choose_spec
    have hy := (choose_index y).choose_spec
    exact hx.2.trans (((chart_eq he hx.1 hy.1).mpr (congrArg Subtype.val h)).trans hy.2.symm)
  intro z
  obtain ⟨i,hi,h⟩ := vector_index z
  let x : Fibre D he hn v :=
    ⟨⟨_,chart_ne he hi⟩,(graph D he hn _ _).mpr ⟨v,i,hi,rfl,rfl⟩⟩
  have hx := (choose_index x).choose_spec
  exact ⟨x,Subtype.ext (((chart_eq he hx.1 hi).mp hx.2.symm).trans h)⟩

theorem fibre_card (v : Vec d) :
    Nat.card (Fibre D he hn v) = (choices n v).card :=
  (Nat.card_congr (fibreEquiv D he hn v)).trans (by simp)

theorem finite_fibre (A : Classes H) : {x : Punctured he | forget D he hn x = A}.Finite := by
  obtain ⟨v,rfl⟩ := D.onto A
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (fibreEquiv D he hn v).symm)

end FiniteHilbert.BinaryForms.Marked
