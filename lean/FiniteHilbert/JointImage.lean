import FiniteHilbert.JointRank

/-!
# Reindexing joint parameters

The joint parameter count depends only on the set of classes occurring,
even for a tuple with repetitions.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {ι κ : Type*} {H : HF} {I : Set ι}

theorem entries_image (g : ι → κ) (x : κ → Table H) :
    entries x (g '' I) = entries (x ∘ g) I := by
  simp only [entries,Set.biUnion_image,Function.comp_def]

theorem jointRank_image (k : Subfield ℂ) (f : κ → Classes H)
    (g : ι → κ) (hi : I.Finite) :
    jointRank k f (g '' I) = jointRank k (f ∘ g) I := by
  choose x hx using fun j ↦ minimum_table k (f j)
  rw [jointRank_eq (hi.image g) hx,entries_image]
  exact (jointRank_eq hi (x := x ∘ g) (fun i ↦ hx (g i))).symm

theorem jointRank_range (k : Subfield ℂ) [Finite ι] (x : ι → Classes H) :
    jointRank k id (Set.range x) = jointRank k x Set.univ := by
  rw [← Set.image_univ,jointRank_image k id _ Set.finite_univ]
  rfl

end FiniteHilbert.Parameters
