import FiniteHilbert.FixedCross
import FiniteHilbert.PairedWeights

/-! Outside the small transitive cases, each independent support point gives a different mark. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

variable {m n t : ℕ} {L : Subfield ℂ} {hd : 2 ≤ d}

theorem IndependentSupport.rigid_weights (hu : IndependentSupport k u)
    (hp : ¬ PairedOrSmall u) {π : Equiv.Perm (Fin d)} (h : u ∘ π ∈ images u)
    (b : Fin d) : u (π b) = u b := by
  by_cases hs : 5 ≤ distinct u
  · exact hu.rigid hs h b
  have h₃ : ¬ distinct u ≤ 3 := fun e ↦ hp (Or.inl e)
  have h₄ : distinct u = 4 := by omega
  have hn : ¬ Marked.Partners u := fun e ↦ hp (Or.inr ⟨h₄,e⟩)
  rw [partners_iff] at hn
  push_neg at hn
  obtain ⟨m,hm⟩ := hn
  obtain ⟨a,rfl⟩ := (weightCount_pos (u := u) (m := m)).mp (by omega)
  apply hu.fixed_four h₄ h (a := a)
  apply (weight_unique a).mp hm
  rw [← mult_perm,images.mult_eq h]

theorem IndependentSupport.marks_iff (hu : IndependentSupport k u) (hp : ¬ PairedOrSmall u) :
    Marked.vector u i = Marked.vector u j ↔ u i = u j := by
  refine ⟨fun he ↦ ?_,Marked.same_point⟩
  obtain ⟨π,hπ,rfl⟩ := Marked.same_vector.mp he
  exact (hu.rigid_weights hp hπ i).symm

theorem IndependentSupport.count_weights (hu : IndependentSupport k u)
    (hp : ¬ PairedOrSmall u) (P : ℕ → Prop) :
    (Marked.vectors u P).card = (Marked.marks u P).card :=
  common_card (f := Marked.vector u) (g := u) (fun _ _ ↦ hu.marks_iff hp) _

def weightBound (u : Vec d) (m : ℕ) : ℕ :=
  if PairedOrSmall u then min 1 (weightCount u m) else weightCount u m

theorem SameProfile.weightBound_eq (h : SameProfile u v) (m : ℕ) :
    weightBound u m = weightBound v m := by
  simp only [weightBound,h.paired,h.2]

theorem weightBound_small (h : PairedOrSmall u) (i : Fin d) : weightBound u (mult u i) = 1 := by
  rw [weightBound,if_pos h,min_eq_left]
  exact weightCount_pos.mpr ⟨i,rfl⟩

theorem vector_bound (u : Vec d) (m : ℕ) :
    (Marked.vectors u (· = m)).card ≤ weightBound u m := by
  unfold weightBound
  split
  · rename_i h
    refine le_min ?_ (Marked.card_le_marks _ _)
    by_cases he : ∃ i, mult u i = m
    · obtain ⟨i,rfl⟩ := he
      rw [h.single,Finset.card_singleton]
    have hh : weightCount u m = 0 := Nat.eq_zero_of_not_pos (mt weightCount_pos.mp he)
    exact (Marked.card_le_marks u (· = m)).trans (hh.le.trans (by decide))
  exact Marked.card_le_marks _ _

theorem count_of_rigid
    (hr : ¬ PairedOrSmall u → ∀ i j, Marked.vector u i = Marked.vector u j ↔ u i = u j) (m : ℕ) :
    (Marked.vectors u (· = m)).card = weightBound u m := by
  by_cases hp : PairedOrSmall u
  · by_cases he : ∃ i, mult u i = m
    · obtain ⟨i,rfl⟩ := he
      rw [hp.single,Finset.card_singleton,weightBound_small hp]
    have hh := Nat.eq_zero_of_not_pos (mt (weightCount_pos (u := u) (m := m)).mp he)
    exact le_antisymm (vector_bound _ _) (by simp [weightBound,hh])
  rw [weightBound,if_neg hp]
  exact common_card (hr hp) _

theorem IndependentSupport.count_eq (hu : IndependentSupport k u) (m : ℕ) :
    (Marked.vectors u (· = m)).card = weightBound u m :=
  count_of_rigid (fun hp _ _ ↦ hu.marks_iff hp) m

end FiniteHilbert.BinaryForms
