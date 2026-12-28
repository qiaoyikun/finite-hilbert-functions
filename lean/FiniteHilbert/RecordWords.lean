import FiniteHilbert.ProfileSupport

/-! Encode each block by continuations followed by its terminal letter. -/
noncomputable section
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {K : Type*} {n : ℕ} {L : Blocks K} {S : Finset K}

def words (S : Finset K) : List (Option S) → Blocks K
  | [] => []
  | some s :: w => (s.val,1) :: words S w
  | none :: w => match words S w with
    | [] => []
    | (s,m) :: L => (s,m+1) :: L

theorem word_prefix (s : S) (m : ℕ) (w : List (Option S)) :
    words S (List.replicate m none ++ some s :: w) = (s.val,m+1) :: words S w := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,words,ih]

theorem record_word (hv : valid L) (hs : rootsOf L ⊆ S) :
    ∃ w : List (Option S), w.length = size L ∧ words S w = L ∧
      (w = [] ∨ ∃ v s, w = v ++ [some s]) := by
  induction L with
  | nil => exact ⟨[],rfl,rfl,Or.inl rfl⟩
  | cons z L ih =>
    obtain ⟨s,m⟩ := z
    obtain ⟨hm,hv⟩ := (valid_cons ..).mp hv
    rw [show rootsOf ((s,m)::L) = insert s (rootsOf L) by simp [rootsOf],
      Finset.insert_subset_iff] at hs
    obtain ⟨w,hw,he,hl⟩ := ih hv hs.2
    cases m with
    | zero => omega
    | succ m =>
      refine ⟨List.replicate m none ++ some ⟨s,hs.1⟩ :: w,?_,?_,Or.inr ?_⟩
      · simp [size_cons,hw]; omega
      · rw [word_prefix,he]
      rcases hl with rfl | ⟨v,t,rfl⟩
      · exact ⟨_,_,rfl⟩
      exact ⟨List.replicate m none ++ some ⟨s,hs.1⟩ :: v, t, by simp⟩

end FiniteHilbert.Segre.Collision
