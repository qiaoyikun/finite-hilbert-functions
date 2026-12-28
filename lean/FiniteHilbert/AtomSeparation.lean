import FiniteHilbert.AtomScores
import FiniteHilbert.AtomRigidity

/-!
# The only possible exchanges of two-point labels

The three scores separate the atoms through degree thirteen, except
for one pair each in degrees seven and eight. Larger degrees have
already been treated by the comparison argument.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Common
open scoped Classical

variable {d i j a b : ℕ}
open Presentation Parameters Descent
variable {H G : HF} {D : Diagram H d} {E : Diagram G d}
variable {k K : Subfield ℂ} {S : Set (Classes H)} {T : Set (Classes G)}
variable (h : FieldVertices D k S) (g : FieldVertices E K T)
variable (q : S ≃o T) {J : Finset ℕ}

def tied (d i j : ℕ) : Prop :=
  i = j ∨ (d = 7 ∧ (i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3)) ∨
    (d = 8 ∧ (i = 3 ∨ i = 4) ∧ (j = 3 ∨ j = 4))

instance (d i j : ℕ) : Decidable (tied d i j) := by unfold tied; infer_instance

def separated (d : ℕ) : Bool := (indices d).all fun i ↦
  (indices d).all fun j ↦ decide (score d i = score d j → tied d i j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem low_separated {d : ℕ} (hd : d < 14) : separated d = true := by
  interval_cases d <;> decide

theorem tied_index (hi : Valid d i) : tied d i (index h g q i) := by
  by_cases hd : 14 ≤ d
  · exact Or.inl (high_index h g q hd hi).symm
  have ht := low_separated (lt_of_not_ge hd)
  simp only [separated,List.all_eq_true,decide_eq_true_eq] at ht
  exact ht i (List.mem_toFinset.mp (mem_indices.mpr hi)) _
    (List.mem_toFinset.mp (mem_indices.mpr (index_valid h g q hi))) (score_map h g q hi)

theorem fixes_atoms (h₇ : d ≠ 7) (h₈ : d ≠ 8) (hi : Valid d i) :
    q (atom h hi) = atom g hi := by
  have ht := tied_index h g q hi
  simp [tied,h₇,h₈] at ht
  rw [map_atom]
  apply Subtype.ext
  exact congrArg E.twoPoint ht.symm

end FiniteHilbert.BinaryForms.Common
