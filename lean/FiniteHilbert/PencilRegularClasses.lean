import FiniteHilbert.PencilSimilarity
import FiniteHilbert.TensorEquivalence

/-! The criterion on actual isomorphism classes. -/
noncomputable section
open HilbertModality FiniteHilbert.Congruence FiniteHilbert.SymSq
namespace FiniteHilbert.RegularPencil

variable {n : ℕ} {A B : Projection n 2} {a b : Classes [1,n,2]}

theorem class_iff (ha : law A ∈ orbit a) (hb : law B ∈ orbit b)
    (h : Regular (tensor A) first) (k : Regular (tensor B) first) :
    a = b ↔ ProjectiveSimilarity (op h) (op k) := by
  rw [class_tensor ha hb,← orbit_tensor (surj_of_orbit ha) (surj_of_orbit hb),
    orbit_congruence (surj_of_orbit ha) (surj_of_orbit hb)]
  exact classification h k (tensor_symm A) (tensor_symm B)

end FiniteHilbert.RegularPencil
