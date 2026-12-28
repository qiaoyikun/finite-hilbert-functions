import FiniteHilbert.AtomAction

/-!
# Rigidity of the atoms in all degrees from fourteen onward

For each adjacent pair of indices find two more labels so that the
two triple sums lie on opposite sides of d, allowing equality. The
isomorphism must then act increasingly on the entire index interval.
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
variable (q : S ≃o T)

theorem next_index (hd : 14 ≤ d) (hi : 1 ≤ i) (hj : i+1 ≤ d/2) :
    index h g q i < index h g q (i+1) := by
  have step (a b : ℕ) (ha : 1 ≤ a ∧ a ≤ d/2) (hb : 1 ≤ b ∧ b ≤ d/2)
      (ha' : a ≠ i ∧ a ≠ i+1) (hb' : b ≠ i ∧ b ≠ i+1) (hab : a ≠ b)
      (hs : i+a+b ≤ d ∧ d ≤ i+1+a+b) : index h g q i < index h g q (i+1) :=
    compare_indices h g q ⟨hi,by omega⟩ ⟨by omega,hj⟩ ha hb (by omega)
      ha'.1.symm hb'.1.symm ha'.2.symm hb'.2.symm hab hs.1 hs.2
  by_cases last : i+1 = d/2
  · apply step (d/2-2) (d-i-(d/2-2)) <;> omega
  by_cases mid : d = 2*i+1+d/2
  · apply step (d/2-1) (i+2) <;> omega
  by_cases edge : d-i-d/2 = i ∨ d-i-d/2 = d/2
  · apply step (d/2) (d-i-d/2-1) <;> omega
  apply step (d/2) (d-i-d/2) <;> omega

theorem index_ge (hd : 14 ≤ d) (hi : Valid d i) : i ≤ index h g q i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    by_cases hi' : i = 0
    · subst i
      exact (index_valid h g q hi).1
    exact (Nat.succ_le_iff.mpr ((ih ⟨by omega,le_trans (Nat.le_succ _) hi.2⟩).trans_lt
      (next_index h g q hd (by omega) hi.2)))

theorem high_index (hd : 14 ≤ d) (hi : Valid d i) : index h g q i = i := by
  have he := index_ge g h q.symm hd (index_valid h g q hi)
  rw [index_symm] at he
  exact le_antisymm he (index_ge h g q hd hi)

theorem high_atom (hd : 14 ≤ d) (hi : Valid d i) : q (atom h hi) = atom g hi := by
  rw [map_atom]
  apply Subtype.ext
  exact congrArg E.twoPoint (high_index h g q hd hi)

end FiniteHilbert.BinaryForms.Common
