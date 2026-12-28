import FiniteHilbert.AtomDimensions
import FiniteHilbert.TerminalShifts

/-!
# The two numerical shifts between complementary binary orders

The formulas apply to every order isomorphism, regardless of how
it acts on the positive-dimensional strata.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Common

open Terminal Presentation
variable {d : ℕ}

theorem lower_twice (d : ℕ) : 2 * (lower 2 d).sum = d*(d+1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [lower,List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,Rows.binary_monomials,mul_add]
    rw [lower] at ih
    rw [ih]
    ring

theorem radical_twice (hd : 2 ≤ d) (m : ℕ) :
    2 * radicalDim (profile 2 d m) + 2 = d*(d+1) + 2*m := by
  have hh := Terminal.head 2 m hd
  have he : (profile 2 d m).sum = 1 + radicalDim (profile 2 d m) := by
    generalize profile 2 d m = H at hh ⊢
    cases H with
    | nil => simp at hh
    | cons a L =>
      simp at hh
      rw [hh]
      rfl
  have hl : (profile 2 d m).sum = (lower 2 d).sum + m := by simp [profile]
  rw [← lower_twice]
  omega

theorem radical_gap (hd : 2 ≤ d) :
    radicalDim (relations d) = radicalDim (outputs d) + (d-1) := by
  have ht := (duality hd).radical_sum
  have he : lastSize (relations d) = d := by rw [relations_eq hd,last_size]
  rw [he,last_size] at ht
  omega

theorem linear_gap (hd : 2 ≤ d) :
    radicalDim (outputs d) + radicalDim (relations d) - 2 = (d-1)*(d+3) := by
  have he := radical_twice hd 1
  rw [radical_gap hd]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ d by omega)
  rw [Nat.add_sub_cancel_left]
  unfold outputs
  ring_nf at he ⊢
  omega

theorem square_gap (hd : 2 ≤ d) :
    radicalDim (relations d)^2 = radicalDim (outputs d)^2 +
      2*(d-1) + (d-1)^2*(d+3) := by
  have he : 2 ≤ radicalDim (outputs d) := by
    simpa [outputs,Terminal.emb _ _ hd] using emb_le_rad (outputs d)
  have hq : radicalDim (outputs d) + radicalDim (relations d) = 2 + (d-1)*(d+3) := by
    rw [← linear_gap hd]
    omega
  calc
    _ = radicalDim (outputs d)^2 +
        (d-1)*(radicalDim (outputs d) + radicalDim (relations d)) := by rw [radical_gap hd]; ring
    _ = _ := by rw [hq]; ring

theorem shifts (hd : 2 ≤ d) (f : Classes (outputs d) ≃o Classes (relations d))
    (x : Classes (outputs d)) :
    fiberDimension (f x) = fiberDimension x ∧
    derivations (f x) = derivations x + 2*(d-1) ∧
    orbitDimension (f x) = orbitDimension x + (d-1)^2*(d+3) := by
  have hf := presentation (outputDiagram hd) (relationDiagram hd) (by omega) f x
  have he : lastSize (relations d) = d := by rw [relations_eq hd,last_size]
  have hh : lastSize (outputs d) ≤ lastSize (relations d) := by rw [he,last_size]; omega
  have hc := (duality hd).flip.comparisons hh hf
  rw [he,last_size,Terminal.emb _ _ hd] at hc
  rw [linear_gap hd,← mul_assoc (d-1),← sq] at hc
  exact ⟨hf,hc⟩

theorem no_labelled_iso (hd : 2 ≤ d) (f : Classes (outputs d) ≃o Classes (relations d)) :
    ¬ ∃ x, orbitDimension (f x) = orbitDimension x ∨ derivations (f x) = derivations x := by
  rintro ⟨x,hx⟩
  obtain ⟨_,ha,ho⟩ := shifts hd f x
  have ht : 0 < (d-1)^2*(d+3) := by
    have : 0 < d-1 := by omega
    positivity
  omega

end FiniteHilbert.BinaryForms.Common
