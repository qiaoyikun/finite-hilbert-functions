import FiniteHilbert.SquareRestriction
import FiniteHilbert.SplitGenerators

/-! A split surjection converts a common-radical limit into a smaller restriction. -/
noncomputable section
open HilbertModality Module LinearMap Filter
open FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Compression

variable {n m r k : ℕ} {A : Projection n k} {B : Projection m k} {D : Projection r k}

theorem unpad (h : ∀ Y : Projection n k,
    ¬Function.Injective (tensor Y) → SymSq.Fixed.Limit A Y) (hm : m < n)
    (D : Projection m k) : Cut A D := by
  obtain ⟨f,u,hu⟩ := split_over (show finrank ℂ (Vec m) ≤ finrank ℂ (Vec n) by
    simpa [Vec] using hm.le)
  have hi : ¬Function.Injective (tensor (pull D f LinearMap.id)) := by
    intro ht
    have hf : Function.Injective f := by
      intro x y he
      apply ht
      apply LinearMap.ext
      intro z
      rw [tensor_pull,tensor_pull,he]
    have hh := LinearMap.finrank_le_finrank_of_injective hf
    exact hm.not_ge (by simpa [Vec] using hh)
  simpa only [pull_back D hu] using (cut_iff.mpr (h _ hi)).pull u

end FiniteHilbert.Segre.Compression
