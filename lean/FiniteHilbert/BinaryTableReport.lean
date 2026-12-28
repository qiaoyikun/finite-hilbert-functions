import FiniteHilbert.BinaryRational
import FiniteHilbert.BinarySplitInput
import FiniteHilbert.BinaryAnswer
import FiniteHilbert.Descent

/-!
# Integral multiplication reports from factors or binomial coefficients
-/

open HilbertModality
namespace FiniteHilbert.BinaryForms

variable {d : ℕ}

structure Tables where
  multiplier : ℕ
  scaled : List ℤ
  relation : SparseTable
  output : SparseTable

def tableReport (d : ℕ) (t : ℕ → ℚ) : Tables :=
  let m := common d t
  let z := fun i ↦ scaledEntry m i (t i)
  let p := integerTables d z
  ⟨m,List.ofFn fun i : Fin d ↦ z (i.val+1),p.1.sparse,p.2.sparse⟩

def input (ts : List ℚ) (q : ℕ) := if q = 0 then 1 else ts.getD (q-1) 0

def coefficientTables (ts : List ℚ) := tableReport ts.length (input ts)
def splitTables (u : Fin d → ℚ) := tableReport d (splitParameters u)

theorem tableReport_correct (hd : 2 ≤ d) (t : ℕ → ℚ) :
    (tableReport d t).relation.Represents (atRelation hd (fun i ↦ t i)) ∧
    (tableReport d t).output.Represents (atOutput hd (fun i ↦ t i)) := by
  obtain ⟨h,g⟩ := rationalTables_correct t hd
  exact ⟨h.sparse,g.sparse⟩

theorem coefficientTables_correct {ts : List ℚ} (hd : 2 ≤ ts.length) :
    (coefficientTables ts).relation.Represents (atRelation hd (fun i ↦ input ts i)) ∧
    (coefficientTables ts).output.Represents (atOutput hd (fun i ↦ input ts i)) :=
  tableReport_correct hd _

theorem splitTables_correct (hd : 2 ≤ d) (u : Fin d → ℚ) :
    (splitTables u).relation.Represents ((relationDiagram hd).rat u) ∧
    (splitTables u).output.Represents ((outputDiagram hd).rat u) := by
  obtain ⟨hr,ho⟩ := split_vertices hd (Rat.castHom ℂ) u
  rw [Diagram.rat,Diagram.rat,← hr,← ho]
  exact tableReport_correct hd _

theorem both_integral (hd : 2 ≤ d) (t : ℕ → ℚ) :
    Descent.HasForm ℤ (atRelation hd (fun i ↦ t i)) ∧
    Descent.HasForm ℤ (atOutput hd (fun i ↦ t i)) :=
  (tableReport_correct hd t).imp Descent.hasForm_of_sparse Descent.hasForm_of_sparse

theorem reported_values (d : ℕ) (t : ℕ → ℚ) :
    (tableReport d t).multiplier ≠ 0 ∧ (tableReport d t).scaled.length = d ∧
    ∀ i : Fin d, ((tableReport d t).scaled.getD i.val 0 : ℂ) =
      ((tableReport d t).multiplier : ℂ)^(i.val+1) * t (i.val+1) := by
  refine ⟨common_ne t d,List.length_ofFn,fun i ↦ ?_⟩
  rw [List.getD_eq_getElem _ _ (by simp [tableReport])]
  simp only [tableReport,List.getElem_ofFn]
  exact cleared_cast t (Nat.succ_pos _) i.isLt

end FiniteHilbert.BinaryForms
