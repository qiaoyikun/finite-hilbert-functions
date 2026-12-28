import FiniteHilbert.SupportWeights

/-! Select one block for every folded multiplicity in a
prescribed set. Distinct labels force distinct blocks. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Common
open scoped Classical

variable {d r s : ℕ} {u v : Vec d} {z : ℂ} {J : Finset ℕ}

def demand (J : Finset ℕ) := ∑ j ∈ J, j
def capacity (d : ℕ) (J : Finset ℕ) := J.card + (d - demand J)

structure Selection (u : Vec d) (J : Finset ℕ) where
  point : ℕ → ℂ
  mem : ∀ j ∈ J, point j ∈ support u
  injective : Set.InjOn point (J : Set ℕ)
  right_le : ∀ j ∈ J, j ≤ weightAt u (point j)

/-- Use either the actual multiplicity or its smaller complementary
value. In both cases a point carries a single label at most its weight. -/
theorem choose_points (f : ℕ → ℕ) (hf : ∀ j, f j ≤ j)
    (h : ∀ j ∈ J, ∃ i, f (mult u i) = j) : Nonempty (Selection u J) := by
  have h₁ (j : ℕ) : ∃ x, j ∈ J → x ∈ support u ∧ f (weightAt u x) = j := by
    by_cases hj : j ∈ J
    · obtain ⟨i,hi⟩ := h j hj
      exact ⟨u i,fun _ ↦ ⟨belongs u i,hi⟩⟩
    exact ⟨0,fun h' ↦ (hj h').elim⟩
  choose p hp using h₁
  refine ⟨⟨p,fun j hj ↦ (hp j hj).1,?_,fun j hj ↦ (hp j hj).2.symm.trans_le (hf _)⟩⟩
  intro i hi j hj he
  rw [← (hp i hi).2,← (hp j hj).2,he]

theorem selection (h : J ⊆ sizes u) : Nonempty (Selection u J) :=
  choose_points (fun m ↦ min m (d-m)) (fun _ ↦ min_le_left _ _)
    (fun _ hj ↦ mem_sizes.mp (h hj))

namespace Selection
variable (p : Selection u J)

theorem selected : J.image p.point ⊆ support u := by
  intro z hz
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
  exact p.mem j hj

def remaining := support u \ J.image p.point

theorem left_card : p.remaining.card + J.card = distinct u := by
  have h := Finset.card_sdiff_add_card_eq_card p.selected
  rw [Finset.card_image_of_injOn p.injective] at h
  exact h

theorem sum (f : ℂ → ℕ) :
    ∑ z ∈ support u, f z = (∑ z ∈ p.remaining, f z) + ∑ j ∈ J, f (p.point j) := by
  rw [← Finset.sum_sdiff (f := f) p.selected,Finset.sum_image p.injective]
  rfl

theorem left_le (z : ℂ) (hz : z ∈ p.remaining) : 1 ≤ weightAt u z :=
  weightAt_pos (Finset.mem_sdiff.mp hz).1

theorem bounds :
    (∑ z ∈ p.remaining, weightAt u z) + (∑ j ∈ J, weightAt u (p.point j)) = d ∧
    p.remaining.card ≤ ∑ z ∈ p.remaining, weightAt u z ∧
    demand J ≤ ∑ j ∈ J, weightAt u (p.point j) := by
  refine ⟨(p.sum _).symm.trans (weightAt_sum _),?_,Finset.sum_le_sum p.right_le⟩
  simpa using (Finset.sum_le_sum p.left_le)

include p

theorem support_le :
    demand J ≤ d ∧ distinct u ≤ capacity d J := by
  obtain ⟨_,_,_⟩ := p.bounds
  have := p.left_card
  unfold capacity
  omega

theorem full_weights (he : distinct u = capacity d J) (m : ℕ) :
    weightCount u m = (if 1 = m then d-demand J else 0) + if m ∈ J then 1 else 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := p.bounds
  have hc := p.left_card
  unfold capacity at he
  have hl := (Finset.sum_eq_sum_iff_of_le p.left_le).mp (by simp; omega)
  have hr := (Finset.sum_eq_sum_iff_of_le p.right_le).mp (by change demand J = _; omega)
  rw [weightCount_sum,p.sum]
  apply congrArg₂ (· + ·)
  · rw [Finset.sum_congr (s₂ := p.remaining) (g := fun _ ↦ if 1 = m then 1 else 0)
        rfl (fun z hz ↦ by rw [← hl z hz])]
    by_cases h₄ : 1 = m
    · simp only [if_pos h₄,Finset.sum_const,smul_eq_mul,mul_one]
      omega
    simp [h₄]
  · rw [Finset.sum_congr (s₂ := J) (g := fun j ↦ if j = m then 1 else 0) rfl
        (fun j hj ↦ by rw [← hr j hj])]
    exact Finset.sum_ite_eq' _ _ (fun _ ↦ 1)

end Selection

theorem support_le (h : J ⊆ sizes u) :
    demand J ≤ d ∧ distinct u ≤ capacity d J :=
  (selection h).some.support_le

theorem full_weights (h : J ⊆ sizes u) (he : distinct u = capacity d J) (m : ℕ) :
    weightCount u m = (if 1 = m then d-demand J else 0) + if m ∈ J then 1 else 0 :=
  (selection h).some.full_weights he m

theorem full_profile (hu : J ⊆ sizes u) (hv : J ⊆ sizes v)
    (he : distinct u = capacity d J) (he' : distinct v = capacity d J) :
    SameProfile u v :=
  ⟨he.trans he'.symm,funext fun m ↦ (full_weights hu he m).trans (full_weights hv he' m).symm⟩

end FiniteHilbert.BinaryForms.Common
