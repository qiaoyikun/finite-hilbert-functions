import FiniteHilbert.SignedTable

/-!
# The three powers of the radical in the cubic chart
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

open Module

theorem word_mem (p : Point) (i j t : ℕ) (h : t+1 ≤ i+j) :
    word p i j ∈ Words.layer B deg t := by
  have h3 (h : t ≤ 2) (a b : ℂ) : a • B 5 + b • B 6 ∈ Words.layer B deg t :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Words.word_mem B deg 5 h))
      (Submodule.smul_mem _ _ (Words.word_mem B deg 6 h))
  unfold word
  split <;> first
    | exact Submodule.zero_mem _
    | exact h3 (by omega) _ _
    | (apply Words.word_mem; simp [deg,xp,yp]; omega)

theorem factor (i : Fin 7) (h : 0 < deg i) :
    ∃ r s, xp i = xp r + xp s ∧ yp i = yp r + yp s ∧ deg i = deg s + 1 := by
  decide +revert

theorem powers (p : Point) (t : ℕ) : powerFromOne (law p) t = Words.layer B deg t := by
  apply Words.powers
  · intro i j
    rw [law_basis]
    apply word_mem
    unfold deg
    have := pos i
    have := pos j
    omega
  intro i r
  induction r generalizing i with
  | zero => simp [powerFromOne]
  | succ r ih =>
    intro h
    obtain ⟨a,b,hx,hy,he⟩ := factor i (by omega)
    rw [powerFromOne]
    refine Submodule.subset_span ⟨B a,B b,ih b (by omega),?_⟩
    rw [law_basis,← hx,← hy,basis_word]

theorem ranks (p : Point) (t : ℕ) (ht : t ≤ 3) :
    finrank ℂ (powerFromOne (law p) t) = (H.drop (t+1)).sum := by
  rw [powers,Words.layer_rank,Nat.card_eq_fintype_card]
  interval_cases t <;> decide

theorem mem (p : Point) : law p ∈ X H := by
  refine ⟨by decide,comm p,assoc p,?_,ranks p⟩
  exact Submodule.finrank_eq_zero.mp (ranks p 3 le_rfl)

end FiniteHilbert.BinaryPencil
