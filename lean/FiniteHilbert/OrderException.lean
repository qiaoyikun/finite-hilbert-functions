import FiniteHilbert.OrderCriterion

/-!
# The sole collision of vertex and cover counts

At (9,11) the shorter Hilbert function has four maximal chains
and all the longer ones have five. Their algebra lengths and their
last nonzero degrees already separate the two possibilities.
-/

open HilbertModality
namespace FiniteHilbert.OrderShape

variable {H K : HF}

abbrev short : HF := [1,2,2,2,2,1]

def long (s : ℕ) : HF := [1,2,2,2] ++ block 1 s

def shortRow : Row short := .f4one 3 (by decide)

def longRow (s : ℕ) (hs : 4 ≤ s) : Row (long s) := .f4long 2 s (by decide) hs

theorem short_counts : Length.size short = (9,11) ∧ chains short = 4 :=
  ⟨Length.size_of_row shortRow, chains_row shortRow⟩

theorem long_counts (s : ℕ) (hs : 4 ≤ s) :
    Length.size (long s) = (9,11) ∧ chains (long s) = 5 :=
  ⟨Length.size_of_row (longRow s hs), chains_row (longRow s hs)⟩

theorem short_ne_long (s : ℕ) (hs : 4 ≤ s) :
    ¬ Nonempty (Classes short ≃o Classes (long s)) := by
  rintro ⟨q⟩
  have h := (invariants q).2
  rw [short_counts.2, (long_counts s hs).2] at h
  contradiction

theorem short_of_shape (r : Row H) (h : r.orderShape = .ladder 3) : H = short := by
  cases r <;> simp [Row.orderShape] at h
  case f4one => subst_vars; rfl
  case f4long => split at h <;> contradiction

theorem long_of_shape (r : Row H) (h : r.orderShape = .triangle 2) :
    ∃ s, 4 ≤ s ∧ H = long s := by
  cases r <;> simp [Row.orderShape] at h
  case f4long t s ht hs =>
    split at h
    · contradiction
    obtain rfl := OrderShape.triangle.inj h
    exact ⟨s,hs,rfl⟩

theorem exception_iff (r : Row H) :
    Length.size H = (9,11) ↔ H = short ∨ ∃ s, 4 ≤ s ∧ H = long s := by
  constructor
  · intro h
    have e := (recover r).symm
    rw [h] at e
    by_cases hc : chains H = 4
    · rw [hc] at e
      exact .inl (short_of_shape r e)
    · right
      apply long_of_shape r
      rw [e]
      simp [identify,hc]
  rintro (rfl | ⟨s, hs, rfl⟩)
  · exact short_counts.1
  · exact (long_counts s hs).1

theorem exception_counts (r : Row H) (h : Length.size H = (9,11)) :
    (chains H = 4 ∧ H.sum = 10 ∧ H.length = 6) ∨
    (chains H = 5 ∧ 11 ≤ H.sum ∧ 8 ≤ H.length) := by
  rcases (exception_iff r).mp h with rfl | ⟨s,hs,rfl⟩
  · exact .inl ⟨short_counts.2,rfl,rfl⟩
  right
  refine ⟨(long_counts s hs).2, ?_⟩
  simp [long, block, List.sum_replicate]
  omega

/-- Algebra length or last nonzero degree can replace the third count. -/
theorem fixed_length (r : Row H) (s : Row K)
    (he : H.sum = K.sum ∨ H.length = K.length) :
    Nonempty (Classes H ≃o Classes K) ↔ Length.size H = Length.size K := by
  by_cases h : Length.size H = (9,11)
  · refine ⟨fun ⟨q⟩ ↦ (invariants q).1, fun ep ↦ ?_⟩
    have h₁ := exception_counts r h
    have h₂ := exception_counts s (ep.symm.trans h)
    have hc : chains H = chains K := by omega
    rw [shape_iff r s, ← recover r, ← recover s, ep, hc]
  exact pair_iff r s h

end FiniteHilbert.OrderShape
