import FiniteHilbert.WeightPartitions
import FiniteHilbert.ExactSources

/-!
# Deciding the size of an exact neighbourhood

The values zero, one and two in the calculation denote the empty,
singleton and infinite cases. Repeated input labels have no effect.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Exact
open scoped Classical

variable {d m n : ℕ} {u v : Vec d} {J : Finset ℕ} {l r : List ℕ}
open Presentation Parameters Descent
variable {H G : HF} (D : Diagram H d) {E : Diagram G d}
variable {k K : Subfield ℂ} {S : Set (Classes H)} {T : Set (Classes G)}
variable {x y : Classes H}

def rows (d : ℕ) (l : List ℕ) := l.map fun n ↦ min n (d-n)

def sameSet (l r : List ℕ) :=
  l.all r.contains && r.all l.contains

theorem sameSet_iff : sameSet l r ↔ l.toFinset = r.toFinset := by
  simp only [sameSet,Bool.and_eq_true,List.all_eq_true,List.contains_iff]
  rw [le_antisymm_iff]
  simp [Finset.le_iff_subset, Finset.subset_iff]

theorem rows_eq (d : ℕ) (l : List ℕ) : (rows d l).toFinset = folded d l := by
  ext i
  simp [rows,folded]

def test (d n : ℕ) (r : List ℕ) :=
  (partitions d).any fun l ↦ decide (n ≤ l.length) && sameSet (rows d l) r

theorem test_iff : test d n r ↔ Fits d r.toFinset n := by
  simp only [test,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,sameSet_iff,
    rows_eq,mem_partitions,Fits]

def code (d : ℕ) (r : List ℕ) := if test d 4 r then 2 else if test d 3 r then 1 else 0

def readCode (a : ℕ) : ℕ∞ := if a = 2 then ⊤ else if a = 1 then 1 else 0

theorem code_correct (h : FieldVertices D k S) (r : List ℕ) :
    (sources D r.toFinset ∩ S).encard = readCode (code d r) := by
  rw [size D h,code]
  simp only [test_iff]
  split_ifs <;> rfl

end FiniteHilbert.BinaryForms.Exact
