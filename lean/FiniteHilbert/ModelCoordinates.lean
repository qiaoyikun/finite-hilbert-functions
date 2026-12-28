import FiniteHilbert.ModelRecovery

/-! Recover a full binary form over any coefficient field containing the chosen root. -/
open FiniteHilbert.BinaryForms HilbertModality
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {d : ℕ} {hd : 2 ≤ d} {φ : K →+* ℂ}
variable {A : Classes (relations d)} {C : Classes (outputs d)} {Y : Grid K} {z : K}

def coordinates (d : ℕ) (Y : Grid K) (z : K) : ℕ → K :=
  let v := readVector d Y z
  fun j ↦ v ⟨d-j,Nat.lt_succ_of_le (Nat.sub_le d j)⟩ / d.choose j

theorem coordinates_map (φ : K →+* ℂ) (d : ℕ) (Y : Grid K) (z : K) :
    φ ∘ coordinates d Y z = Marked.entries (readVector d (send φ Y) (φ z)) := by
  funext j
  rw [← readVector_map,Marked.entries]
  simp [coordinates]

theorem value_map (φ : K →+* L) (Y : Grid K) (z : K) :
    φ (value Y z) = value (send φ Y) (φ z) := by
  have he : height (send φ Y) = height Y := by simp [send,height]
  simp only [value,he,map_sum,map_mul,map_pow,entry_map]

theorem ModelTable.dual {B : Grid ℂ} (h : ModelTable hd A C B) :
    (duality hd).dual A = C := by
  obtain ⟨u,_,rfl,rfl,_⟩ := h.first
  exact (output_vertex hd u).symm

theorem ModelTable.realizes (h : ModelTable hd A C (send φ Y)) (hz : value Y z = 0) :
    ∃ hb : full (suffix d) (φ ∘ coordinates d Y z) ≠ 0,
      atForm hd _ hb = A ∧ (duality hd).dual (atForm hd _ hb) = C := by
  have hroot : value (send φ Y) (φ z) = 0 := by rw [← value_map,hz,map_zero]
  obtain ⟨u,i,he,hi⟩ := h.bijective.1 hroot
  rw [coordinates_map,← hi]
  obtain ⟨hb,ha⟩ := Marked.realizes hd u i
  exact ⟨hb,ha.trans he,(congrArg _ (ha.trans he)).trans h.dual⟩

theorem ModelTable.linear_root (h : ModelTable hd A C (send φ Y)) (he : height Y = 1) :
    value Y (-entry Y 0 0) = 0 := by
  have h₁ : height (send φ Y) = 1 := by simpa [height,send] using he
  apply φ.injective
  rw [value_map,map_neg,entry_map,map_zero]
  exact (h.linear ⊥ h₁).2.1

end FiniteHilbert.Moments
