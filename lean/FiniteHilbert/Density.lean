import FiniteHilbert.LengthGrowth
import FiniteHilbert.AllFunctions

/-!
# A lower bound for the number of all admissible Hilbert functions

Append a descending list of distinct positive parts to a first
part chosen to make the total length exact. The same estimate bounds
the proportions of modality zero, one and at most one.
-/

noncomputable section
open HilbertModality HilbertModality.Counts Finset
namespace FiniteHilbert.Length

theorem admissible_partition (L : List ℕ) (hp : ∀ a ∈ L, 0 < a)
    (hs : L.Pairwise (· ≥ ·)) : Admissible (1 :: L) := by
  refine Bool.and_eq_true_iff.mpr ⟨by simpa [wellFormed] using hp,List.all_eq_true.mpr ?_⟩
  intro i hi
  have hi' : i < L.length - 1 := List.mem_range.mp hi
  refine decide_eq_true (le_trans ?_ (Lex.raise_ge i _))
  change L.getD (i+1) 0 ≤ L.getD i 0
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : i < L.length),
    List.getElem?_eq_getElem (by omega : i+1 < L.length),Option.getD_some]
  exact List.pairwise_iff_getElem.mp hs i (i+1) (by omega) (by omega) (by omega)

private def fromSubset (l : ℕ) (S : Finset ℕ) : HF :=
  1 :: (l-1-∑ i ∈ S, i) :: S.sort (· ≥ ·)

private theorem fromSubset_injective (l : ℕ) : Function.Injective (fromSubset l) := by
  intro S T h
  simpa [fromSubset] using congrArg (fun L : HF ↦ (L.drop 2).toFinset) h

private theorem fromSubset_mem {l t : ℕ} (ht : 1 ≤ t) (hl : (t+2).choose 2 ≤ l)
    {S : Finset ℕ} (hs : S ⊆ Icc 1 t) : fromSubset l S ∈ admissible l := by
  have hb : (∑ i ∈ S, i) ≤ (t+1).choose 2 := by
    rw [Nat.choose_two_right,← sum_range_id]
    exact sum_le_sum_of_subset fun i hi ↦ mem_range.mpr
      (Nat.lt_succ_of_le (mem_Icc.mp (hs hi)).2)
  rw [Nat.choose_succ_succ (t+1) 1,Nat.choose_one_right] at hl
  change t+1+(t+1).choose 2 ≤ l at hl
  have hu : t ≤ l-1-∑ i ∈ S, i := by omega
  apply mem_admissible.mpr
  constructor
  · apply admissible_partition
    · exact List.forall_mem_cons.mpr ⟨by omega,
        fun _ h ↦ (mem_Icc.mp (hs ((mem_sort _).mp h))).1⟩
    exact List.Pairwise.cons (fun _ h ↦ (mem_Icc.mp (hs ((mem_sort _).mp h))).2.trans hu)
      (sort_sorted _ _)
  have he : (S.sort (· ≥ ·)).sum = ∑ i ∈ S, i := by
    simpa using (List.sum_toFinset id (sort_nodup (· ≥ ·) S)).symm
  rw [fromSubset,List.sum_cons,List.sum_cons,he]
  omega

/-- No restriction on the embedding dimension or the last degree. -/
theorem denominator_exponential {l t : ℕ} (ht : 1 ≤ t) (hl : (t+2).choose 2 ≤ l) :
    2^t ≤ denominator l := by
  have hc : (Icc 1 t).powerset.card = 2^t := by simp [Nat.card_Icc]
  rw [← hc,denominator]
  exact card_le_card_of_injOn (fromSubset l)
    (fun _ h ↦ fromSubset_mem ht hl (mem_powerset.mp h)) (fromSubset_injective l).injOn


theorem denominator_sqrt {l : ℕ} (hl : 5 ≤ l) :
    2^(Nat.sqrt (2*l)-2) ≤ denominator l := by
  have h : 3 ≤ Nat.sqrt (2*l) := Nat.le_sqrt.mpr (by omega)
  apply denominator_exponential (by omega)
  rw [Nat.sub_add_cancel (show 2 ≤ Nat.sqrt (2*l) by omega),Nat.choose_two_right]
  have hs := (Nat.mul_le_mul_left (Nat.sqrt (2*l))
    (Nat.sub_le (Nat.sqrt (2*l)) 1)).trans (Nat.sqrt_le _)
  omega

open Filter Topology

private theorem sqrt_limit : Tendsto (fun l : ℕ ↦ Nat.sqrt (2*l)+1) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b*b)] with l hl
  exact le_trans (Nat.le_sqrt.mpr (show b*b ≤ 2*l by omega)) (Nat.le_succ _)

/-- The denominator dominates every fixed power of the length. -/
theorem denominator_growth (k : ℕ) :
    Tendsto (fun l : ℕ ↦ (l : ℝ)^k / denominator l) atTop (𝓝 0) := by
  have ht := ((tendsto_pow_const_div_const_pow_of_one_lt (2*k)
    (by norm_num : (1 : ℝ) < 2)).comp sqrt_limit).const_mul 8
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := 0)) ht
  · filter_upwards with l
    positivity
  filter_upwards [eventually_ge_atTop 5] with l hl
  let s := Nat.sqrt (2*l)
  have hs : 3 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hu : (l : ℝ) ≤ ((↑(s+1) : ℝ)^2) := by
    exact_mod_cast (show l ≤ (s+1)^2 from le_trans (by omega : l ≤ 2*l)
      (Nat.lt_succ_sqrt' _).le)
  have hd : (2:ℝ)^(s-2) ≤ denominator l := by exact_mod_cast denominator_sqrt hl
  change _ ≤ 8 * ((↑(s+1) : ℝ)^(2*k) / 2^(s+1))
  rw [pow_mul,show (2:ℝ)^(s+1) = 2^(s-2)*8 by
    rw [show s+1 = s-2+3 by omega,pow_add];norm_num]
  have ht : 0 < (2:ℝ)^(s-2) := by positivity
  rw [← mul_div_assoc,mul_comm (8:ℝ),mul_div_mul_right _ _ (by norm_num : (8:ℝ) ≠ 0)]
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hu k) ht hd

theorem sparse_of_slope {u : ℕ → ℕ} {c : ℝ}
    (h : Tendsto (fun l ↦ (u l : ℝ) / l) atTop (𝓝 c)) (k : ℕ) :
    Tendsto (fun l : ℕ ↦ (l : ℝ)^k * u l / denominator l) atTop (𝓝 0) := by
  have hh := h.mul (denominator_growth (k+1))
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with l hl
  have hl' : (l:ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
  rw [pow_succ,← mul_div_assoc,mul_comm ((l:ℝ)^k),← mul_assoc,
    div_mul_cancel₀ _ hl',mul_comm]

/-- All three densities tend to zero faster than any inverse power.
The denominator counts every admissible Hilbert function. -/
theorem sparse_modalities (k : ℕ) :
    Tendsto (fun l : ℕ ↦ (l : ℝ)^k * num l / denominator l) atTop (𝓝 0) ∧
    Tendsto (fun l : ℕ ↦ (l : ℝ)^k * g l / denominator l) atTop (𝓝 0) ∧
    Tendsto (fun l : ℕ ↦ (l : ℝ)^k * a l / denominator l) atTop (𝓝 0) :=
  ⟨sparse_of_slope num_limit k,sparse_of_slope (slope g (3/4) (g_bounded.trans one_log)) k,
    sparse_of_slope (slope a 2 a_log) k⟩

end FiniteHilbert.Length
