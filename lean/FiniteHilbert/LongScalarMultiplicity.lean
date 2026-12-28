import FiniteHilbert.DenseCounts
import FiniteHilbert.LongScalarTargets

/-! The multiplicities computed by gcds agree with the blocks in the order theorem. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.Dense
namespace FiniteHilbert.LongScalar

variable {K : Type*} [Field K] {φ : K →+* ℂ} {n r l d e : ℕ}
variable {a b : ℕ → K} {p q : ℂ[X]} {u : Vec r} {v : Vec l}

open FiniteHilbert.BinaryForms
variable [DecidableEq K] {i j : ℕ}


theorem roots_list (u : Vec r) :
    (split u).roots = Finset.univ.val.map u := by
  have h := roots_multiset_prod_X_sub_C (Finset.univ.val.map u)
  rw [Multiset.map_map] at h
  exact h

theorem support_roots (u : Vec r) :
    (split u).roots.toFinset = BinaryForms.support u := by
  ext z
  simp [roots_list]

theorem multiplicity_list (u : Vec r) (i : Fin r) :
    rootMultiplicity (u i) (split u) = mult u i := by
  rw [← count_roots,roots_list,Multiset.count_map,← Finset.filter_val]
  change (Finset.univ.filter fun j ↦ u i = u j).card = _
  unfold mult BinaryForms.block
  congr 1
  exact Finset.filter_congr fun _ _ ↦ eq_comm

theorem distinct_read (h : Reads φ n a p) (hp : p ≠ 0)
    (he : p = C p.leadingCoeff * split u) :
    gap (degrees n (n+2) a) 0 = distinct u := by
  rw [gap_zero h hp,he,roots_C_mul _ (leadingCoeff_ne_zero.mpr hp),support_roots]
  rfl

theorem size_read (h : Reads φ n a p) (hp : p ≠ 0)
    (he : p = C p.leadingCoeff * split u) (hj : 0 < j) (hn : j ≤ n) :
    0 < Dense.blocks (degrees n (n+2) a) j ↔ ∃ i, mult u i = j := by
  rw [blocks_eq h hp hj hn,Finset.card_pos]
  have hs : p.roots = (split u).roots := by
    calc
      _ = (C p.leadingCoeff * split u).roots := congrArg Polynomial.roots he
      _ = _ := roots_C_mul _ (leadingCoeff_ne_zero.mpr hp)
  simp only [Finset.Nonempty,Finset.mem_filter,← count_roots,hs,support_roots,
    BinaryForms.mem_support]
  simp only [count_roots]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,hi⟩
    exact ⟨i,(multiplicity_list u i).symm.trans hi⟩
  rintro ⟨i,hi⟩
  exact ⟨u i,⟨i,rfl⟩,(multiplicity_list u i).trans hi⟩

end FiniteHilbert.LongScalar
