import FiniteHilbert.OrderMarks
import FiniteHilbert.OddSupport

/-! Uniform bound for unmarked descent and two oddness criteria.
Count the marked classes, or count the distinct points themselves. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical

variable {d : ℕ} {u v w : Vec d} {i j : Fin d} {σ : ℂ ≃+* ℂ}
variable {s t : Index d → ℂ}
variable {k L : Subfield ℂ} {hd : 2 ≤ d}
open Parameters
variable {B : Finset (Vec (d+1))} {q r : ℕ}
open Descent
variable {P : ℕ → Prop} {t m : ℕ}

variable (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
include hL

theorem quadratic :
    ∃ E : IntermediateField L ℂ, FiniteDimensional L E ∧ Module.finrank L E ≤ 2 ∧
      HasForm E ((relationDiagram hd).map u) ∧ HasForm E ((outputDiagram hd).map u) :=
  (marks hL (fun _ ↦ True)).quadratic hL
    ⟨_,Marked.mem_vectors.mpr ⟨⟨0,by omega⟩,trivial,rfl⟩⟩

theorem odd_vectors (ho : Odd (Marked.vectors u P).card) :
    HasForm L ((relationDiagram hd).map u) ∧ HasForm L ((outputDiagram hd).map u) :=
  (marks hL P).odd hL ho

theorem odd_marks (ho : Odd (Marked.marks u P).card) :
    HasForm L ((relationDiagram hd).map u) ∧ HasForm L ((outputDiagram hd).map u) := by
  apply (odd_points hL P).odd hL
  rw [← Finset.odd_sum_iff_odd_card_odd,pointCount_sum]
  exact ho

theorem odd_support (ho : Odd (distinct u)) :
    HasForm L ((relationDiagram hd).map u) ∧ HasForm L ((outputDiagram hd).map u) := by
  apply odd_marks (P := fun _ ↦ True) hL
  simpa [Marked.marks,distinct,support] using ho

theorem odd_degree (ho : Odd d) :
    HasForm L ((relationDiagram hd).map u) ∧ HasForm L ((outputDiagram hd).map u) :=
  odd_marks hL ((Brackets.odd_points u).mpr ho)

end FiniteHilbert.BinaryForms.Ordered
