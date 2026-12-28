import FiniteHilbert.MultiplicityRows
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The factors by multiplicity partition all marks, with no repeated root. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {φ : K →+* ℂ}
variable {n d j k m t : ℕ} {z : ℂ} {u : Fin d → ℂ} {i : Fin d}
variable {B : Grid K} {Y : Grid ℂ}

theorem level_root : (levelPoly u t m).eval z = 0 ↔
    ∃ i, mult u i = m ∧ sample u t i = z :=
  distinctProduct_zero.trans mem_piece

theorem level_monic (u : Fin d → ℂ) (t m : ℕ) : (levelPoly u t m).Monic :=
  distinctProduct_monic _

theorem level_separable (u : Fin d → ℂ) (t m : ℕ) : (levelPoly u t m).Separable :=
  distinctProduct_separable _

theorem level_coprime (ht : Separates u t) (hm : m ≠ n) :
    IsCoprime (levelPoly u t m) (levelPoly u t n) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro z
  change (levelPoly u t m).eval z ≠ 0 ∨ (levelPoly u t n).eval z ≠ 0
  by_contra! h
  obtain ⟨i,hi,rfl⟩ := level_root.mp h.1
  obtain ⟨j,hj,he⟩ := level_root.mp h.2
  have := Marked.same_mult ((separates_iff ht j i).mp he)
  exact hm (hi.symm.trans (this.symm.trans hj))

theorem level_progress (ht : Separates u t) (m : ℕ) :
    (∏ j ∈ Finset.range m, levelPoly u t (j+1)) * distinctProduct (later u t m) =
      rootsAt u t := by
  induction m with
  | zero => simp [later_zero,rootsAt]
  | succ m ih =>
    have h := subset_product (later u t m) (numeratorPoly (packet u t) (d-m))
    obtain ⟨h₁,h₂⟩ := split_pieces ht m
    rw [h₁,h₂] at h
    rw [Finset.prod_range_succ,mul_assoc,levelPoly,h]
    exact ih

theorem level_product (ht : Separates u t) :
    ∏ j ∈ Finset.range d, levelPoly u t (j+1) = rootsAt u t := by
  simpa [later_end,distinctProduct] using level_progress ht d

theorem level_degree (ht : Separates u t) (m : ℕ) :
    (levelPoly u t m).natDegree = (Marked.vectors u (· = m)).card :=
  (distinctProduct_degree _).trans (piece_card ht _)

theorem level_bound (ht : Separates u t) (hm : 0 < m) :
    (levelPoly u t m).natDegree ≤ d / m :=
  (level_degree ht m).trans_le (Marked.count_bound u hm)

end FiniteHilbert.Moments
