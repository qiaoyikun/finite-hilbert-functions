import HilbertModality.Full
import Mathlib.Data.List.GetD

/-!
# Full growth before a last degree of arbitrary size
-/

open HilbertModality
namespace FiniteHilbert.Terminal

def lower (n d : ℕ) : HF := (List.range d).map (monomialCount n)
def profile (n d q : ℕ) : HF := lower n d ++ [q]

variable {n d q i : ℕ}

@[simp] theorem lower_length (n d) : (lower n d).length = d := by simp [lower]

@[simp] theorem degree (n d q) : lastDegree (profile n d q) = d := by
  simp [lastDegree,profile]

theorem coeff_lt (n q) (hi : i < d) :
    coeff (profile n d q) i = monomialCount n i := by
  rw [coeff,List.getD_eq_getElem _ _ (by simp [profile]; omega)]
  simp only [profile,List.getElem_append_left (by simpa using hi : i < (lower n d).length)]
  simp [lower]

theorem last (n d q) : coeff (profile n d q) d = q := by
  rw [coeff,List.getD_eq_getElem _ _ (by simp [profile])]
  simp [profile,List.getElem_append_right]

theorem emb (n q) (hd : 2 ≤ d) : embDim (profile n d q) = n := by
  rw [embDim,coeff_lt n q hd]
  simp [monomialCount]

theorem head (n q) (hd : 2 ≤ d) : (profile n d q).head? = some 1 := by
  have h := coeff_lt n q (show 0 < d by omega)
  rw [coeff,List.getD_eq_getElem _ _ (by simp [profile])] at h
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simp [profile]),h]
  simp [monomialCount]

theorem well (hn : 0 < n) (hd : 2 ≤ d) (hq : 0 < q) :
    wellFormed (profile n d q) = true := by
  rw [wellFormed,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
  refine ⟨head n q hd,fun x hx ↦ decide_eq_true ?_⟩
  have hm := List.mem_of_mem_tail hx
  rcases List.mem_append.mp hm with h|h
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact Nat.choose_pos (by omega)
  simpa using (List.mem_singleton.mp h).symm ▸ hq

theorem full (hn : 0 < n) (hd : 2 ≤ d) :
    f1 (profile n d (monomialCount n d)) = true := by
  simp only [f1,emb _ _ hd,degree,head _ _ hd,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,List.all_eq_true,List.mem_range]
  refine ⟨⟨⟨hn,by omega⟩,trivial⟩,fun i hi ↦ ?_⟩
  rcases (show i+1 ≤ d from hi).eq_or_lt with he|he
  · rw [he,last]
  exact coeff_lt _ _ he

theorem tail_sum (n q) (h : i ≤ d) :
    ((profile n d q).drop i).sum = ((lower n d).drop i).sum + q := by
  rw [profile,List.drop_append_of_le_length (by simpa using h),List.sum_append]
  simp

end FiniteHilbert.Terminal
