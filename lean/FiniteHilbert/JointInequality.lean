import FiniteHilbert.JointRank

/-!
# Submodularity of the parameter count on subsets of a tuple
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli AlgebraicIndependent
namespace FiniteHilbert.Parameters

variable {ι : Type*} {H : HF} {I J : Set ι} {B C : Set ℂ}
  (k : Subfield ℂ)

theorem trSize_submod (hB : B.Finite) (hC : C.Finite) :
    trSize k (B ∩ C) + trSize k (B ∪ C) ≤ trSize k B + trSize k C := by
  have ht {A : Set ℂ} (ha : A.Finite) : (matroid k ℂ).eRk A < ⊤ :=
    ((matroid k ℂ).eRk_le_encard A).trans_lt ha.encard_lt_top
  have h := ENat.toNat_le_toNat ((matroid k ℂ).eRk_submod B C)
    (ENat.add_lt_top.mpr ⟨ht hB,ht hC⟩).ne
  rwa [ENat.toNat_add (ht (hB.inter_of_left C)).ne (ht (hB.union hC)).ne,
    ENat.toNat_add (ht hB).ne (ht hC).ne] at h

variable (f : ι → Classes H)

theorem jointRank_submod (hI : I.Finite) (hJ : J.Finite) :
    jointRank k f (I ∩ J) + jointRank k f (I ∪ J) ≤ jointRank k f I + jointRank k f J := by
  choose x hx using fun i ↦ minimum_table k (f i)
  rw [jointRank_eq (hI.inter_of_left J) hx,jointRank_eq (hI.union hJ) hx,
    jointRank_eq hI hx,jointRank_eq hJ hx]
  have he : entries x (I ∪ J) = entries x I ∪ entries x J := Set.biUnion_union _ _ _
  rw [he]
  have hm : entries x (I ∩ J) ⊆ entries x I ∩ entries x J :=
    Set.subset_inter (entries_mono x Set.inter_subset_left)
      (entries_mono x Set.inter_subset_right)
  exact (Nat.add_le_add_right (trSize_mono k ((entries_finite x hI).inter_of_left _) hm) _).trans
    (trSize_submod k (entries_finite x hI) (entries_finite x hJ))

theorem jointRank_insert (hI : I.Finite) {i : ι} (hi : i ∈ I) (j : ι) :
    count k (f i) + jointRank k f (insert j I) ≤ jointRank k f I +
      (count k (f j) + count (classField k (f j)) (f i)) := by
  have h := jointRank_submod k f hI ((Set.finite_singleton i).insert j)
  have he : I ∪ ({j,i} : Set ι) = insert j I := by
    rw [Set.union_insert,Set.union_singleton,Set.insert_eq_of_mem hi]
  rw [he,jointRank_pair] at h
  have hl : {i} ⊆ I ∩ ({j,i} : Set ι) := Set.singleton_subset_iff.mpr ⟨hi,by simp⟩
  have hh := jointRank_mono k f (hI.inter_of_left _) hl
  rw [jointRank_singleton] at hh
  exact (Nat.add_le_add_right hh _).trans h

end FiniteHilbert.Parameters
