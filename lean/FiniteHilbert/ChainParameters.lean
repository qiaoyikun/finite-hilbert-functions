import FiniteHilbert.JointInequality
import FiniteHilbert.RelativeDrop

/-!
# Joint parameters of an entire specialization chain

The chain runs from its most special vertex at index zero to its
source at index n. Each strict comparison uses one dimension in
addition to the parameters that are new at that step.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {H : HF} (k : Subfield ℂ)
  (f : ℕ → Classes H) (n : ℕ)

theorem chain_joint_bound (h : ∀ i < n, f i < f (i+1)) :
    jointRank k f (Set.Iic n) + orbitDimension (f 0) + n ≤ tableMax k (f n) := by
  induction n with
  | zero =>
    have he : Set.Iic (0 : ℕ) = {0} := by ext i; simp
    rw [he,jointRank_singleton,Nat.add_zero,tableMax]
  | succ n ih =>
    have hm := ih (fun i hi ↦ h _ (by omega))
    have hd := relative_drop k (h n (by omega))
    have ht := jointRank_insert k f (Set.finite_Iic n) (Set.mem_Iic.mpr le_rfl) (n+1)
    have he : Set.Iic (n+1) = insert (n+1) (Set.Iic n) := by
      ext i
      simp only [Set.mem_Iic,Set.mem_insert_iff]
      omega
    rw [he]
    unfold tableMax at hm ⊢
    omega

theorem chain_relative_bound (h : ∀ i < n, f i < f (i+1)) :
    jointRank (classField k (f n)) f (Set.Iic n) + orbitDimension (f 0) + n ≤
      orbitDimension (f n) := by
  have h0 := (relative_zero_iff k (f n) (f n)).mpr le_rfl
  simpa only [tableMax,h0,zero_add] using chain_joint_bound (classField k (f n)) f n h

theorem chain_fields (h : ∀ i < n, f i < f (i+1))
    (he : orbitDimension (f 0) + n = orbitDimension (f n)) :
    ∀ i ≤ n, classField k (f i) ≤ classField k (f n) := by
  have hd := chain_relative_bound k f n h
  intro i hi
  have hl := jointRank_mono (classField k (f n)) f (Set.finite_Iic n)
    (Set.singleton_subset_iff.mpr (show i ∈ Set.Iic n from hi))
  rw [jointRank_singleton] at hl
  exact (relative_zero_iff k (f n) (f i)).mp (by omega)

end FiniteHilbert.Parameters
