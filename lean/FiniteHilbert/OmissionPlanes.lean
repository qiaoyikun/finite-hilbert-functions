import FiniteHilbert.OmittedLines
import FiniteHilbert.IntermediatePlanes

/-!
# Large relation planes with only scalar linear stabilizers

Take all differences of pure powers and extend inside the kernel
of n+1 tests. Each missing coordinate determines the sum of the
other off-diagonal coefficients in its row.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H : HF} {r : ℕ}
variable (hd : 2 ≤ lastDegree H)
variable {n : ℕ}


theorem omission_test (hn : 3 ≤ embDim H) {S : Submodule ℂ (W H)}
    (hl : diagonalPlane H ≤ S) (hu : S ≤ LinearMap.ker (omission H)) :
    DiagonalTest hd S := by
  intro T hT
  have h (i j) := hu (hT _ (hl (difference_mem (H := H) i j)))
  let j : Fin (embDim H) := ⟨0,by omega⟩
  refine ⟨T j j,fun i ↦ ?_⟩
  have ht := row_rigid hn (v := T i) (i := i)
    (fun l hl' ↦ omitted_entry hd T i l hl' (h i l))
  rw [equal_entries hd T i j (h i j)] at ht
  exact ht

theorem large_plane (hn : 3 ≤ embDim H) (hr : embDim H - 1 ≤ r)
    (hu : r + (1 + embDim H) ≤ finrank ℂ (W H)) :
    ∃ S : Submodule ℂ (W H), finrank ℂ S = r ∧ DiagonalTest hd S := by
  have := finiteDimensional_trunc H
  have hl : finrank ℂ (diagonalPlane H) ≤ r := by rw [diagonal_rank hd (by omega)]; exact hr
  have hh := kernel_bound (r := r) (omission H)
    (by simpa [Module.finrank_prod,Module.finrank_pi] using hu)
  obtain ⟨S,h₁,h₂,h₃⟩ := intermediate (omission_kernel hd) hl hh
  exact ⟨S,h₃,omission_test hd hn h₁ h₂⟩

end FiniteHilbert.Terminal
