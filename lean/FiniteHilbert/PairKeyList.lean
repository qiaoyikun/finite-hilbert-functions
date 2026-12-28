import FiniteHilbert.RegularKeys

/-! Choose one ordering of the two partitions before mapping the product to names. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {m n r : ℕ} {l k l' k' : List ℕ} {S T : NonColumn n}
  {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}
variable {z w : RegKey}

def namePairs (m r : ℕ) : List (List ℕ × List ℕ) :=
  (names m ×ˢ names r).filter (fun t ↦ decide (m ≠ r ∨ t.1 ≤ t.2))

def duoKeys (m r : ℕ) := (namePairs m r).map (Function.uncurry pairKey)

theorem mem_namePairs : (l,k) ∈ namePairs m r ↔
    l ∈ names m ∧ k ∈ names r ∧ (m ≠ r ∨ l ≤ k) := by
  simp [namePairs,List.mem_product,and_assoc]

theorem mem_duoKeys : z ∈ duoKeys m r ↔
    ∃ (P : Nat.Partition m) (Q : Nat.Partition r), z = duoKey P Q := by
  rw [duoKeys,List.mem_map]
  constructor
  · rintro ⟨⟨l,k⟩,h,rfl⟩
    obtain ⟨hl,hk,_⟩ := mem_namePairs.mp h
    obtain ⟨P,rfl⟩ := mem_names.mp hl
    obtain ⟨Q,rfl⟩ := mem_names.mp hk
    exact ⟨P,Q,rfl⟩
  rintro ⟨P,Q,rfl⟩
  have hp : descending P ∈ names m := mem_names.mpr ⟨P,rfl⟩
  have hq : descending Q ∈ names r := mem_names.mpr ⟨Q,rfl⟩
  by_cases h : m ≠ r ∨ descending P ≤ descending Q
  · exact ⟨(_,_),mem_namePairs.mpr ⟨hp,hq,h⟩,rfl⟩
  push_neg at h
  obtain ⟨rfl,e⟩ := h
  exact ⟨(_,_),mem_namePairs.mpr ⟨hq,hp,.inr e.le⟩,pairKey_comm _ _⟩

theorem name_size (h : l ∈ names m) : l.sum = m := by
  obtain ⟨P,rfl⟩ := mem_names.mp h
  exact descending_sum P

theorem duoKeys_nodup (m r : ℕ) : (duoKeys m r).Nodup := by
  apply List.Nodup.map_on _ (((names_nodup m).product (names_nodup r)).filter _)
  rintro ⟨l,k⟩ h ⟨l',k'⟩ h' e
  obtain ⟨hl,hk,o⟩ := mem_namePairs.mp h
  obtain ⟨hl',hk',o'⟩ := mem_namePairs.mp h'
  rcases pairKey_eq.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  have he := (name_size hl).symm.trans (name_size hk')
  rw [le_antisymm (o.resolve_left (not_not.mpr he)) (o'.resolve_left (not_not.mpr he))]

end FiniteHilbert.Segre.Collision
