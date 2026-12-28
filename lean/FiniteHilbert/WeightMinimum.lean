import FiniteHilbert.WeightProfile

/-! The profile bound uses only the number of points of each weight. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

variable {m n s t : ℕ} {L : Subfield ℂ}

def weightSizes (u : Vec d) : Set ℕ := Set.range fun i ↦ weightCount u (mult u i)

def profileBound (u : Vec d) : ℕ := if distinct u ≤ 4 then 1 else sInf (weightSizes u)

theorem weightCount_pos : 0 < weightCount u m ↔ ∃ i, mult u i = m := by
  rw [weightCount,Finset.card_pos]
  exact ⟨fun ⟨_,h⟩ ↦ let ⟨i,hi,_⟩ := Marked.mem_marks.mp h; ⟨i,hi⟩,
    fun ⟨i,hi⟩ ↦ ⟨_,Marked.mem_marks.mpr ⟨i,hi,rfl⟩⟩⟩

theorem mem_weightSizes : n ∈ weightSizes u ↔ ∃ m, 0 < weightCount u m ∧ weightCount u m = n := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,weightCount_pos.mpr ⟨i,rfl⟩,rfl⟩
  rintro ⟨m,h,rfl⟩
  obtain ⟨i,rfl⟩ := weightCount_pos.mp h
  exact ⟨i,rfl⟩

theorem SameProfile.bound (h : SameProfile u v) : profileBound u = profileBound v := by
  have he : weightSizes u = weightSizes v := by
    ext n
    rw [mem_weightSizes,mem_weightSizes,h.2]
  rw [profileBound,profileBound,h.1,he]

theorem min_weight (hd : 0 < d) (u : Vec d) :
    IsLeast (weightSizes u) (sInf (weightSizes u)) := by
  exact ⟨Nat.sInf_mem ⟨_,⟨0,hd⟩,rfl⟩,fun _ h ↦ Nat.sInf_le h⟩

theorem profileBound_one (hd : 0 < d) :
    profileBound u = 1 ↔ distinct u ≤ 4 ∨ ∃ m, weightCount u m = 1 := by
  unfold profileBound
  split
  · simp_all
  rename_i hs
  rw [or_iff_right hs]
  obtain ⟨m,hm,he⟩ := mem_weightSizes.mp (min_weight hd u).1
  refine ⟨fun h ↦ ⟨m,he.trans h⟩,?_⟩
  rintro ⟨j,hj⟩
  have := Nat.sInf_le (s := weightSizes u) (mem_weightSizes.mpr ⟨j,by omega,hj⟩)
  omega

end FiniteHilbert.BinaryForms
