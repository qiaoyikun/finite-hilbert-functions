import FiniteHilbert.DiagonalPencil
import FiniteHilbert.FixedRecord
import FiniteHilbert.FixedLimitClasses
import FiniteHilbert.SegreBinary
import FiniteHilbert.SegreClassification

/-! Diagonal laws and the projective equivalence of their simple spectra. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.Operator
namespace FiniteHilbert.Segre.Diagonal

open scoped Classical
open Four
variable {n j : ℕ} {u : Vec n} {t : ℂ} {x y : Classes [1,n,2]}
open SymSq Congruence RegularPencil

theorem has (u : Vec n) : Fixed.Has (pencil u) (singles u) :=
  ⟨regular u,by rw [ratio_eq]; exact record u⟩

theorem law_iff (u : Vec n) (x : Classes [1,n,2]) :
    law (pencil u) ∈ orbit x ↔ Represents (singles u) x := by
  constructor
  · intro he
    obtain ⟨h,hL⟩ := has u
    exact ⟨_,h,he,hL⟩
  rintro ⟨A,h,ha,hL⟩
  exact Fixed.input_subset ha ((show Fixed.Has A (singles u) from ⟨h,hL⟩).orbit (has u))

def list (hn : 2 ≤ n) (hu : Function.Injective u) : Lists n :=
  ⟨singles u,admissible hn hu,size_singles u⟩

def ofSlopes (hn : 2 ≤ n) (hu : Function.Injective u) : Classes [1,n,2] :=
  (list hn hu).point

theorem represents (hn : 2 ≤ n) (hu : Function.Injective u) :
    Represents (singles u) (ofSlopes hn hu) :=
  (list hn hu).represents

theorem realizes (hn : 2 ≤ n) (hu : Function.Injective u) :
    law (pencil u) ∈ orbit (ofSlopes hn hu) :=
  (law_iff _ _).mpr (represents hn hu)

theorem eq_iff {v : Vec n} (hn : 2 ≤ n) (hu : Function.Injective u) (hv : Function.Injective v) :
    ofSlopes hn hu = ofSlopes hn hv ↔
      ∃ σ : Equiv.Perm (Fin n), v ∘ σ ∈ BinaryForms.images u :=
  ((represents hn hu).eq_iff (represents hn hv)).trans ⟨roots_of_match hu,match_of_roots⟩

end FiniteHilbert.Segre.Diagonal
