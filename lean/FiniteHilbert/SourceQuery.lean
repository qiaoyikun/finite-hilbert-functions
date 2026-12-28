import FiniteHilbert.ScalarDegrees

/-! Common upper covers of prescribed positive labels.
The bound for a tail is the polynomial degree bound n.
An empty label set requests the entire top stratum. -/
open HilbertModality
namespace FiniteHilbert.SourceQuery
open BinaryForms.Common
open LongScalar.Common
variable {n e d : ℕ} {J : Finset ℕ}

inductive Result where
  | empty
  | finite (classes : ℕ)
  | infinite (dimension : ℕ)
  deriving DecidableEq, Repr

def binary (d : ℕ) (J : Finset ℕ) : Result :=
  if demand J ≤ d ∧ 3 ≤ capacity d J then
    if capacity d J = 3 then .finite 1 else .infinite (capacity d J - 3)
  else .empty

def scalar (n : ℕ) (J : Finset ℕ) : Result :=
  let C := candidates n J
  if C = ∅ then .empty
  else if maxRoots n J ≤ 2 then .finite C.card else .infinite (maxRoots n J - 2)

def binary? (d : ℕ) (js : List ℕ) : Option Result :=
  if 2 ≤ d ∧ ∀ j ∈ js, 1 ≤ j ∧ j ≤ d/2 then some (binary d js.toFinset) else none

def scalar? (n : ℕ) (js : List ℕ) : Option Result :=
  if ∀ j ∈ js, 1 ≤ j ∧ j ≤ n then some (scalar n js.toFinset) else none

variable {js : List ℕ} {R : Result}

theorem binary_ok : binary? d js = some R ↔
    2 ≤ d ∧ BinaryForms.Common.Labels d js.toFinset ∧ binary d js.toFinset = R := by
  simp [binary?,BinaryForms.Common.Labels,BinaryForms.Valid,and_assoc]

theorem scalar_ok : scalar? n js = some R ↔
    LongScalar.Common.Labels n js.toFinset ∧ scalar n js.toFinset = R := by
  simp [scalar?,LongScalar.Common.Labels,Nat.succ_le_iff]

theorem binary_reject : binary? d js = none ↔
    d < 2 ∨ ∃ j ∈ js, j = 0 ∨ d/2 < j := by
  simp [binary?]
  rw [imp_iff_not_or,not_le]
  refine or_congr Iff.rfl (exists_congr fun j ↦ and_congr Iff.rfl ?_)
  omega

theorem scalar_reject : scalar? n js = none ↔
    ∃ j ∈ js, j = 0 ∨ n < j := by
  simp [scalar?]
  refine exists_congr fun j ↦ and_congr Iff.rfl ?_
  omega

end FiniteHilbert.SourceQuery
