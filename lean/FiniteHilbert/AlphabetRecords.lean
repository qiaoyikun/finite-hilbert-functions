import FiniteHilbert.RecordWords

/-! Finite words ending with a letter enumerate exactly the positive records on a given support. -/
noncomputable section
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {K : Type*} {n : ℕ} {L : Blocks K} {S : Finset K}

abbrev Alphabet (S : Finset K) (n : ℕ) := (Fin (n-1) → Option S) × S

def recordOf (w : Alphabet S n) := words S (List.ofFn w.1 ++ [some w.2])

theorem word_valid (w : List (Option S)) (s : S) :
    let L := words S (w ++ [some s])
    valid L ∧ rootsOf L ⊆ S ∧ size L = w.length + 1 := by
  induction w with
  | nil => simp [words,rootsOf]
  | cons t w ih =>
    dsimp only at ih ⊢
    rcases t with _ | t
    · rw [List.cons_append,words]
      cases he : words S (w ++ [some s]) with
      | nil => simp [he] at ih
      | cons z L =>
        obtain ⟨a,m⟩ := z
        rw [he,valid_cons,size_cons] at ih
        have hs : rootsOf ((a,m+1)::L) = rootsOf ((a,m)::L) := by simp [rootsOf]
        simp only [valid_cons,hs,size_cons,List.length_cons]
        exact ⟨⟨by omega,ih.1.2⟩,ih.2.1,by omega⟩
    rw [List.cons_append,words,valid_cons,size_cons,List.length_cons]
    refine ⟨⟨by decide,ih.1⟩, ?_, by omega⟩
    rw [show rootsOf ((t.val,1) :: _) = insert t.val (rootsOf (words S (w ++ [some s]))) by
      simp [rootsOf]]
    exact Finset.insert_subset_iff.mpr ⟨t.property,ih.2.1⟩

theorem record_iff (hn : 0 < n) :
    (∃ w : Alphabet S n, recordOf w = L) ↔ valid L ∧ rootsOf L ⊆ S ∧ size L = n := by
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨hv,hs,hd⟩ := word_valid (List.ofFn w.1) w.2
    rw [List.length_ofFn] at hd
    exact ⟨hv,hs,hd.trans (by omega)⟩
  rintro ⟨hv,hs,hd⟩
  obtain ⟨w,hw,he,rfl | ⟨v,t,rfl⟩⟩ := record_word hv hs
  · simp only [List.length_nil] at hw
    omega
  rw [List.length_append,List.length_singleton] at hw
  obtain ⟨g,hg⟩ : ∃ g : Fin (n-1) → Option S, List.ofFn g = v := by
    rw [show n-1 = v.length by omega]
    exact ⟨v.get,List.ofFn_get v⟩
  exact ⟨(g,t),by simpa [recordOf,hg] using he⟩

end FiniteHilbert.Segre.Collision
