import FiniteHilbert.PartitionCoordinates

/-! A pair of partitions is classified up to simultaneous exchange of the two points. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}

theorem pair_zero_one (h : ({a,b} : Finset ℂ) = {0,1}) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  have h0 : (0 : ℂ) ∈ ({a,b} : Finset ℂ) := by rw [h]; simp
  have h1 : (1 : ℂ) ∈ ({a,b} : Finset ℂ) := by rw [h]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at h0 h1
  rcases h0 with rfl|rfl <;> simp_all [eq_comm]

theorem duo_perm (hm : 0 < m) (hr : 0 < r)
    (h : (atPair a b P Q).Perm (atPair 0 1 P' Q')) :
    (P = P' ∧ Q = Q') ∨ (P.parts = Q'.parts ∧ Q.parts = P'.parts) := by
  have hR : rootsOf (atPair a b P Q) = rootsOf (atPair 0 1 P' Q') := by
    ext t
    simp only [rootsOf,List.mem_toFinset,(h.map Prod.fst).mem_iff]
  rw [duo_roots hm hr,duo_roots hm hr] at hR
  have h0 := parts_iff.mp h 0
  have h1 := parts_iff.mp h 1
  rcases pair_zero_one hR with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [atPair,parts_add,label_parts] at h0 h1
    exact .inl ⟨Nat.Partition.ext h0,Nat.Partition.ext h1⟩
  simp [atPair,parts_add,label_parts] at h0 h1
  exact .inr ⟨h1,h0⟩

theorem duo_eq_iff (hm : 0 < m) (hr : 0 < r) (hs : m+r = n) :
    duoNode hm hr hs P Q = duoNode hm hr hs P' Q' ↔
    (P = P' ∧ Q = Q') ∨ (P.parts = Q'.parts ∧ Q.parts = P'.parts) := by
  rw [(duo_rep hm hr hs P Q).eq_iff (duo_rep hm hr hs P' Q')]
  constructor
  · rintro ⟨a,b,c,d,_,_,he⟩
    change (relabel _ (Segre.move a b c d)).Perm _ at he
    rw [relabel_pair] at he
    exact duo_perm hm hr he
  rintro (⟨rfl,rfl⟩|⟨h1,h2⟩)
  · exact Match.refl _
  obtain ⟨a,b,c,d,hd,hp,he⟩ := duo_match (one_ne_zero : (1:ℂ) ≠ 0) P Q
  refine ⟨a,b,c,d,hd,hp,he.trans (parts_iff.mpr fun t ↦ ?_)⟩
  simp only [atPair,parts_add,label_parts,h1,h2,add_comm]

end FiniteHilbert.Segre.Collision
