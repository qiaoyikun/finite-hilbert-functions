import FiniteHilbert.NumericalMinors

/-! The finite tested set is intrinsic to the determinant in the chosen regular chart. -/
noncomputable section
open HilbertModality Module FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.Segre
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

theorem product_root {L : Segre.Blocks ℂ} (h : valid L) (t : ℂ) :
    product L t (-1) = 0 ↔ t ∈ rootsOf L := by
  classical
  induction L with
  | nil => simp [product,rootsOf]
  | cons x L ih =>
    obtain ⟨a,m⟩ := x
    obtain ⟨hm,hL⟩ := (valid_cons ..).mp h
    have hs : rootsOf ((a,m)::L) = insert a (rootsOf L) := by simp [rootsOf]
    change (t + -1*a)^m * product L t (-1) = 0 ↔ _
    rw [hs,Finset.mem_insert,mul_eq_zero,ih hL,neg_one_mul,← sub_eq_add_neg]
    simp [hm.ne',sub_eq_zero]

theorem det_root (h : Regular (tensor A) first) {L : Segre.Blocks ℂ}
    (hl : Records (op h) L) (t : ℂ) :
    determinant A (point t (-1)) = 0 ↔ t ∈ rootsOf L := by
  rw [determinant_eq]
  change Segre.detAt n (law A) t (-1) = 0 ↔ _
  rw [evaluation h hl,mul_eq_zero,product_root hl.pos]
  exact or_iff_right (leading_iff.mpr h)

theorem det_support (h : Regular (tensor A) first) :
    ∃ S : Finset ℂ, S.card ≤ n ∧ ∀ t, t ∈ S ↔ determinant A (point t (-1)) = 0 := by
  obtain ⟨L,hl⟩ := record (op h)
  exact ⟨rootsOf L,(roots_card hl.pos).trans (by simp [hl.dim,Vec]),fun t ↦ (det_root h hl t).symm⟩

end FiniteHilbert.SymSq.Minors
