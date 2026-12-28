import FiniteHilbert.LongScalarUpper
import FiniteHilbert.IndependentTuples
import FiniteHilbert.ParameterSpectrum

/-!
# Exact modality at all long scalar tails

The two free affine coordinates are removed using any pair of distinct roots.
The exceptional lists yield at most the same bound, including degrees 0 and 1.
-/
noncomputable section
open HilbertModality hiding X
open Module Polynomial
open FiniteHilbert.Parameters
namespace FiniteHilbert.LongScalar

variable {d e r l : ℕ} {u : Vec r} {v : Vec l}

def anchored (u : Vec r) : Vec (r+2) := Fin.cons 0 (Fin.cons 1 u)

theorem anchored_range (u : Vec r) :
    Set.range (anchored u) = insert 0 (insert 1 (Set.range u)) := by
  simp only [anchored,Fin.range_cons]

variable (hd : 2 ≤ d) (hl : d < e) (k : Subfield ℂ)

theorem anchored_count (hr : r+2 ≤ d-2) (u : Vec r) :
    count k (algebra hd hl.le (anchored u)) = trSize k (Set.range u) := by
  rw [(normalized_parameters hd hl hr k (anchored u)
    (by simp [anchored_range]) (by simp [anchored_range])).2,anchored_range]
  have hf := Set.finite_range u
  rw [trSize_insert_eq k (hf.insert 1) (zero_mem _),trSize_insert_eq k hf (one_mem _)]

include hd hl

theorem count_le (a : Classes (hilbert d e)) : count k a ≤ d-4 := by
  rcases normal hd hl a with rfl|⟨r,hr,u,rfl⟩
  · rw [origin_count hd hl]
    exact Nat.zero_le _
  exact (count_le_distinct hd hl k hr u).trans
    ((Nat.sub_le_sub_right (range_card_le u) _).trans (by omega))

theorem attained (h : Available k (d-4)) :
    ∃ a : Classes (hilbert d e), count k a = d-4 := by
  by_cases hs : d ≤ 4
  · exact ⟨origin hd hl.le,(origin_count hd hl k).trans (by omega)⟩
  obtain ⟨u,hu⟩ := (available_tuple k _).mp h
  exact ⟨_,(anchored_count hd hl k (by omega) u).trans ((tuple_rank_iff k u).mpr hu)⟩

theorem modality : ModalityExactly (hilbert d e) (d-4) := by
  letI := prime_countable
  apply (exactly_iff (⊥ : Subfield ℂ) _ _).mpr
  refine ⟨attained hd hl _ (available_countable _ _),?_⟩
  rintro _ ⟨a,rfl⟩
  exact count_le hd hl _ a

end FiniteHilbert.LongScalar
