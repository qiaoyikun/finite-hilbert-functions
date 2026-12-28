import FiniteHilbert.OrderedChange
import FiniteHilbert.MarkedHomogeneous

/-! The normalized vector computed with an arbitrary auxiliary point
at infinity is unchanged by a correcting projectivity. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical

variable {d : ℕ} {u v w : Vec d} {i j : Fin d} {σ : ℂ ≃+* ℂ}
variable {s t : Index d → ℂ}
variable {k L : Subfield ℂ} {hd : 2 ≤ d}
open Parameters
variable {B : Finset (Vec (d+1))} {q r : ℕ}


def external (u : Vec d) (x : ℂ) := Marked.normalize d (Marked.polynomial u x)

theorem Change.external_eq (M : Change u σ) {x : ℂ} (hb : M.bot x ≠ 0) :
    external u (M.move x) = σ ∘ external u x := by
  rw [external,external,← Marked.normalize_map,← Marked.permute u M.perm]
  apply (Marked.normalize_eq (Marked.bound _ _) (Marked.bound _ _)).mpr
  apply Marked.affine_at M.nonzero M.action
  exact (div_mul_cancel₀ _ hb).symm

end FiniteHilbert.BinaryForms.Ordered
