import FiniteHilbert.OrderAtSize
import FiniteHilbert.SegreAlgebras

/-! Cyclic pencils agree in all sizes below the determinant. -/
noncomputable section
open FiniteHilbert.PencilIndex
namespace FiniteHilbert.Segre.MinorSharp

variable {n k r s : ℕ} {f g : ℕ → ℕ}

def whole (n : ℕ) : Blocks ℂ := [(0,n)]
def apart (n : ℕ) : Blocks ℂ := [(0,n-1),(1,1)]

theorem cyclic_bounds (n : ℕ) (t : ℂ) (j : ℕ) :
    profile (whole n) t j ≤ j ∧ profile (apart n) t j ≤ j := by
  by_cases ht : (0 : ℂ) = t
  · subst t
    simp [whole,apart]
  simp [whole,apart,ht]
  split <;> omega

theorem cyclic_sizes (hn : 2 ≤ n) : size (whole n) = n ∧ size (apart n) = n := by
  simp [whole,apart]
  omega

theorem cyclic_admissible (hn : 2 ≤ n) : Admissible (whole n) ∧ Admissible (apart n) := by
  refine ⟨⟨by simp [whole]; omega,fun t ↦ ?_⟩,⟨by simp [apart]; omega,fun t ↦ ?_⟩⟩
  · rw [(cyclic_sizes hn).1]
    exact (cyclic_bounds n t 1).1.trans_lt hn
  rw [(cyclic_sizes hn).2]
  exact (cyclic_bounds n t 1).2.trans_lt hn

theorem cyclic_different (n : ℕ) : ¬ Match (whole n) (apart n) := by
  rintro ⟨a,b,c,d,_,_,he⟩
  have hn := he.length_eq
  simp [moved,whole,apart] at hn

theorem cyclic_signature (t : ℂ) (hf : MinimumPair n f (profile (whole n) t))
    (hg : MinimumPair n g (profile (apart n) t)) (hk : k < n) : f k = g k := by
  have hu (j : ℕ) : j ≤ j*(n-k) := Nat.le_mul_of_pos_right j (by omega)
  exact (hf.vanish hk.le fun j _ ↦ (cyclic_bounds n t j).1.trans (hu j)).trans
    (hg.vanish hk.le fun j _ ↦ (cyclic_bounds n t j).2.trans (hu j)).symm

end FiniteHilbert.Segre.MinorSharp
