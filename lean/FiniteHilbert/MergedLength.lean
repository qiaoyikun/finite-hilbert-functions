import FiniteHilbert.MergeRows

/-! Additivity of block lengths over all labels with the same image. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}
variable {R : Blocks K} {rows : List (Blocks K)}
variable {K' : Type*} {f : K → K'}

theorem total_fiber (f : K → K') (s : K') {S : Finset K} (hs : rootsOf L ⊆ S) :
    total (relabel L f) s = ∑ t ∈ S.filter (fun t ↦ f t = s), total L t := by
  induction L with
  | nil => simp [relabel]
  | cons z L ih =>
    obtain ⟨a,m⟩ := z
    have hi : rootsOf ((a,m)::L) = insert a (rootsOf L) := by simp [rootsOf]
    rw [hi,Finset.insert_subset_iff] at hs
    change total ((f a,m) :: relabel L f) _ = _
    simp only [total_cons,Finset.sum_add_distrib,Finset.sum_ite_eq,
      Finset.mem_filter,hs.1,true_and,ih hs.2]

theorem joined_total (rows : List (Blocks K)) (f : K → K') (s : K') :
    total (joined rows f) s = total (relabel rows.flatten f) s := by
  have ha (P Q : Blocks K') : total (P ++ Q) s = total P s + total Q s := by
    simp [total]
  induction rows with
  | nil => rfl
  | cons R rows ih =>
    rw [joined_cons,ha,pack_total,ih,List.flatten_cons]
    simp [relabel,ha]

theorem total_mono (h : ∀ a, total L a ≤ total M a) (f : K → K') (s : K') :
    total (relabel L f) s ≤ total (relabel M f) s := by
  rw [total_fiber f s (Finset.subset_union_left (s₂ := rootsOf M)),
    total_fiber f s (Finset.subset_union_right (s₁ := rootsOf L))]
  exact Finset.sum_le_sum fun a _ ↦ h a

end FiniteHilbert.Segre.Collision
