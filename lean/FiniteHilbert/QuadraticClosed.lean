import FiniteHilbert.QuadraticSymmetry
import Mathlib.Algebra.Polynomial.Eval.Degree
import FiniteHilbert.QuadraticWords
import FiniteHilbert.ClosedEnumeration

/-!
# Exact closed-orbit counts in last degree two

With positive n and r, the number of closed classes of (1,n,r)
is the coefficient of X^r in ∏_{i=1}^n (1 + X^i). The formula gives
zero for an oversized quadratic layer as well.
-/

namespace FiniteHilbert.Monomial.Quadratic
open HilbertModality Finset Enumerate

variable {n r : ℕ} {w : Word n} {D : Finset (Word n)}

def singles (n : ℕ) : Finset (Word n) := univ.image fun i ↦ {i}

theorem card_singles (n : ℕ) : (singles n).card = n := by
  rw [singles,card_image_of_injective _ (fun _ _ h ↦ Multiset.singleton_inj.mp h),
    card_univ,Fintype.card_fin]

theorem mem_singles : w ∈ singles n ↔ w.card = 1 := by
  simp only [singles,mem_image,mem_univ,true_and,Multiset.card_eq_one,eq_comm (b := w)]

def base (n : ℕ) : Finset (Word n) := {0} ∪ singles n

theorem mem_base : w ∈ base n ↔ w.card ≤ 1 := by
  rw [base,mem_union,mem_singleton,mem_singles,← Multiset.card_eq_zero]
  omega

theorem base_prefix (hw : wellFormed [1,n,r] = true) :
    Prefix [1,n,r] 1 (base n) := by
  have hv : singles n ⊆ candidates {0} 0 := by
    intro w h
    apply mem_candidates.mpr
    refine ⟨mem_singles.mp h,?_⟩
    intro i hi
    rw [mem_singleton,← Multiset.card_eq_zero,Multiset.card_erase_of_mem hi,mem_singles.mp h]
    rfl
  apply (prefix_zero hw).extend hv (card_singles n)
  intro i j hij w h
  rw [mem_singles,Multiset.card_add,Multiset.card_singleton] at h ⊢
  exact h

theorem eq_base (h : Prefix [1,n,r] 1 D) : D = base n := by
  have h₁ : layer D 1 = singles n := by
    refine eq_of_subset_of_card_le (fun w hw ↦ mem_singles.mpr (mem_layer.mp hw).2) ?_
    rw [card_singles,h.counts 1 le_rfl]
    exact le_rfl
  have h₀ : truncate D 0 = {0} := by
    ext w
    rw [truncate,mem_filter,mem_singleton,Nat.le_zero,Multiset.card_eq_zero]
    exact and_iff_right_of_imp (fun he ↦ he ▸ h.unit)
  exact h.split.symm.trans (congrArg₂ (· ∪ ·) h₀ h₁)

theorem valid (A : Sized n r) (hw : wellFormed [1,n,r] = true) :
    Prefix [1,n,r] 2 (base n ∪ words A.val) := by
  refine (base_prefix hw).extend ?_ ((card_words _).trans A.property) (words_shifted _)
  intro w h
  apply mem_candidates.mpr
  have hd := words_degree _ h
  refine ⟨hd,fun i hi ↦ mem_base.mpr ?_⟩
  rw [Multiset.card_erase_of_mem hi,hd]
  exact le_rfl

theorem layer_words (A : Shapes n) : layer (base n ∪ words A) 2 = words A := by
  ext w
  rw [mem_layer,mem_union,mem_base]
  exact ⟨fun h ↦ h.1.resolve_left (by omega),fun h ↦ ⟨.inr h,words_degree _ h⟩⟩

def complete (hw : wellFormed [1,n,r] = true) (A : Sized n r) :
    ShiftedDiagrams [1,n,r] :=
  ⟨_,(full_iff (H := [1,n,r])).mp (valid A hw)⟩

theorem complete_bijective (hw : wellFormed [1,n,r] = true) :
    Function.Bijective (complete hw) := by
  constructor
  · intro A B he
    have h : layer (base n ∪ words A.val) 2 = layer (base n ∪ words B.val) 2 :=
      congrArg (fun S ↦ layer S.val 2) he
    rw [layer_words,layer_words] at h
    exact Subtype.ext (words_injective h)
  intro D
  have h : Prefix [1,n,r] 2 D.val := full_iff.mpr D.property
  obtain ⟨_,hc,hs⟩ := mem_choices.mp h.last
  obtain ⟨A,ha⟩ := exists_shape (fun _ h ↦ (mem_layer.mp h).2) hs
  have hr : A.val.card = r := (card_words _).symm.trans ((congrArg Finset.card ha).trans hc)
  refine ⟨⟨A,hr⟩,Subtype.ext ?_⟩
  change base n ∪ words A = D.val
  exact (congrArg₂ (· ∪ ·) (eq_base h.initial).symm ha).trans h.split

noncomputable def closedEquiv (hw : wellFormed [1,n,r] = true) :
    Sized n r ≃ Closed [1,n,r] :=
  (Equiv.ofBijective (complete hw) (complete_bijective hw)).trans (Monomial.closedEquiv hw)

theorem count_closed (hw : wellFormed [1,n,r] = true) :
    count n r = Nat.card (Closed [1,n,r]) :=
  (count_correct n r).trans (Nat.card_congr (closedEquiv hw))

open Polynomial in
theorem closed_formula (hn : 0 < n) (hr : 0 < r) :
    Nat.card (Closed [1,n,r]) = (∏ i ∈ range n, (1 + (X : ℕ[X]) ^ (i+1))).coeff r := by
  have hw : wellFormed [1,n,r] = true := by simp [wellFormed,hn,hr]
  rw [← count_closed hw,count_correct,count_shapes,product_formula]

theorem closed_one_iff (hn : 0 < n) (hr : 0 < r) (h : r ≤ total n) :
    Nat.card (Closed [1,n,r]) = 1 ↔ min r (total n - r) ≤ 2 := by
  have hw : wellFormed [1,n,r] = true := by simp [wellFormed,hn,hr]
  rw [← count_closed hw,count_one_iff h]

theorem closed_symm {s : ℕ} (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (h : r + s = total n) :
    Nat.card (Closed [1,n,r]) = Nat.card (Closed [1,n,s]) := by
  have hw : wellFormed [1,n,r] = true := by simp [wellFormed,hn,hr]
  have hw' : wellFormed [1,n,s] = true := by simp [wellFormed,hn,hs]
  rw [← count_closed hw,← count_closed hw']
  exact count_symm h

open Polynomial in
theorem sum_counts (n : ℕ) : ∑ r ∈ range (total n + 1), count n r = 2^n := by
  have he : (series n).eval 1 = 2^n := by
    induction n with
    | zero => rw [series_zero,eval_one,pow_zero]
    | succ n ih =>
      rw [series_succ,eval_mul,eval_add,eval_one,eval_pow,eval_X,one_pow,ih,pow_succ,one_add_one_eq_two]
  have hd : (series n).natDegree ≤ total n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro r h
    rw [← count_shapes,← count_correct,count_vanish h]
  rw [← he,eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  simp only [count_correct,count_shapes,one_pow,mul_one]

theorem sum_closed (hn : 0 < n) :
    ∑ i ∈ range (total n), Nat.card (Closed [1,n,i+1]) = 2^n-1 := by
  have he := sum_counts n
  rw [sum_range_succ',first_three (Nat.zero_le _) (by decide)] at he
  rw [← he,Nat.add_sub_cancel]
  exact sum_congr rfl fun i _ ↦ (count_closed (n := n) (r := i+1)
    (by simp [wellFormed,hn])).symm

end FiniteHilbert.Monomial.Quadratic
