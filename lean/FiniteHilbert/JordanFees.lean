import FiniteHilbert.RankDrops

/-!
# Coefficients on pairs of Jordan chains

Use a doubled count to treat diagonal blocks uniformly. On opposite
nonzero weights, equal lengths save one coefficient in each direction.
-/
noncomputable section
open Module FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Quadrics.Strings

open scoped Classical

structure Block where
  root : ℂ
  len : ℕ

def trim (a : ℂ) (x : Block) : Block :=
  ⟨x.root,if x.root = a then x.len-1 else x.len⟩

def hits (a : ℂ) (x : Block) : ℕ :=
  if x.root = a ∧ 0 < x.len then 1 else 0

def short (a : ℂ) (x : Block) : ℕ :=
  if x.root = a ∧ x.len = 1 then 1 else 0

def fee (x y : Block) : ℕ :=
  if x.root + y.root = 0 then
    2*min x.len y.len - (if x.root ≠ 0 ∧ x.len = y.len then 1 else 0)
  else 0

theorem fee_comm (x y : Block) : fee x y = fee y x := by
  unfold fee
  rw [add_comm y.root,min_comm y.len]
  by_cases h : x.root + y.root = 0
  · have he : y.root = -x.root := eq_neg_of_add_eq_zero_right h
    simp [he,eq_comm]
  simp [h]

theorem fee_zero_left (x y : Block) (h : x.len = 0) : fee x y = 0 := by
  simp [fee,h]

theorem fee_zero_right (x y : Block) (h : y.len = 0) : fee x y = 0 := by
  simp [fee,h]

theorem hits_trim (a : ℂ) (x : Block) :
    hits a x = hits a (trim a x) + short a x := by
  by_cases he : x.root = a
  · simp [hits,trim,short,he]
    split_ifs <;> omega
  simp [hits,trim,short,he]

theorem fee_zero_shift (x y : Block) (hx : 0 < x.len) (hy : 0 < y.len) :
    fee x y = fee (trim 0 x) (trim 0 y) + 2 * (hits 0 x * hits 0 y) := by
  by_cases h : x.root = 0
  · by_cases h' : y.root = 0
    · simp [fee,hits,trim,h,h',hx,hy]
      omega
    simp [fee,hits,trim,h,h']
  by_cases h' : y.root = 0 <;> simp [fee,hits,trim,h,h']

theorem fee_pair_nat (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    2*min i j - (if i = j then 1 else 0) +
      (if i = 1 then 1 else 0)*(if j = 1 then 1 else 0) =
      2*min (i-1) (j-1) - (if i-1 = j-1 then 1 else 0) + 2 := by
  split_ifs <;> omega

def both (a : ℂ) (x : Block) : Block := trim (-a) (trim a x)

theorem fee_pair_shift {a : ℂ} (ha : a ≠ 0) (x y : Block) (hx : 0 < x.len) (hy : 0 < y.len) :
    fee x y + (short a x * short (-a) y + short (-a) x * short a y) =
      fee (both a x) (both a y) + 2 * (hits a x * hits (-a) y + hits (-a) x * hits a y) := by
  have hn : -a ≠ a := fun e ↦ ha (by linear_combination -e/2)
  by_cases h : x.root + y.root = 0
  · have he : y.root = -x.root := eq_neg_of_add_eq_zero_right h
    by_cases h₁ : x.root = a
    · simpa [both,fee,hits,short,trim,he,h₁,ha,hn,hn.symm,hx,hy] using
        fee_pair_nat x.len y.len hx hy
    by_cases h₂ : x.root = -a
    · simpa [both,fee,hits,short,trim,he,h₂,ha,hn,hn.symm,hx,hy] using
        fee_pair_nat x.len y.len hx hy
    have h₃ : -x.root ≠ a := fun e ↦ h₂ (by linear_combination -e)
    simp [fee,both,hits,short,trim,he,h₁,h₂,h₃]
  simp only [both,fee,h,if_false,trim,hits,short]
  by_cases h₁ : x.root = a
  · have h₂ : y.root ≠ -a := fun e ↦ h (by rw [h₁,e,add_neg_cancel])
    simp [h₁,h₂,hn.symm]
  by_cases h₂ : x.root = -a
  · have h₃ : y.root ≠ a := fun e ↦ h (by rw [h₂,e,neg_add_cancel])
    simp [h₂,h₃,hn]
  simp [h₁,h₂]

end FiniteHilbert.Terminal.Quadrics.Strings
