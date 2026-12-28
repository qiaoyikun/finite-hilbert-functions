import FiniteHilbert.BinaryPolynomial
import FiniteHilbert.SingleOutputBounds
import FiniteHilbert.TerminalSize
import FiniteHilbert.TerminalModality

/-!
# The two binary Hilbert functions in degree d
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

open FiniteHilbert.Presentation

/-- Full growth, ending with d surviving monomials in degree d. -/
def suffix (d : ℕ) := (profile 2 d d).drop 2

abbrev relations (d : ℕ) := two (suffix d)
abbrev outputs (d : ℕ) := profile 2 d 1

variable {d : ℕ}

theorem relations_eq (hd : 2 ≤ d) : relations d = profile 2 d d := by
  have hh := Terminal.head 2 d hd
  have he := Terminal.emb 2 d hd
  unfold relations two suffix
  generalize profile 2 d d = H at hh he ⊢
  match H with
  | [] => simp at hh
  | [_] => simp [embDim,coeff] at he
  | a :: b :: L =>
    change b = 2 at he
    simp at hh
    rw [hh,he]
    rfl

theorem deg_suffix (hd : 2 ≤ d) : deg (suffix d) = d := by
  change lastDegree (relations d) = d
  rw [relations_eq hd,Terminal.degree]

theorem duality (hd : 2 ≤ d) : Paired (relations d) (outputs d) := by
  rw [relations_eq hd]
  exact paired (by decide) hd (by omega) (by decide) (Rows.binary_monomials _).symm

theorem single (hd : 2 ≤ d) : Shape (relations d) 1 := by
  rw [relations_eq hd]
  exact shape (by decide) hd (by omega) (Rows.binary_monomials _).symm

theorem relation_size (hd : 2 ≤ d) : lastSize (relations d) = d := by
  rw [relations_eq hd,lastSize,Terminal.degree,profile]
  simp [List.drop_append_of_le_length (by simp : d ≤ (Terminal.lower 2 d).length),
    List.drop_eq_nil_of_le (show (Terminal.lower 2 d).length ≤ d by simp)]

theorem dimension (hd : 2 ≤ d) :
    familyDimension (Set.univ : Set (Classes (relations d))) = natDim d := by
  rw [(single hd).total_dimension,one_mul,relation_size hd]

theorem bounds (hd : 2 ≤ d) (a : Classes (relations d)) :
    1 ≤ fiberDimension a ∧ fiberDimension a ≤ min 3 d := by
  have ht := ScalarTail.output_bounds hd ((duality hd).dual a)
  rw [(duality hd).fiber_eq] at ht
  have hb := (single hd).orbit_bound a
  rw [one_mul,relation_size hd] at hb
  exact ⟨ht.1,le_min ht.2 hb⟩

end FiniteHilbert.BinaryForms
