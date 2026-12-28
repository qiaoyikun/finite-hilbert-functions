import FiniteHilbert.RealParameters
import FiniteHilbert.AntipodalReal

/-! The paired parametrization has a rational inverse after adjoining
the imaginary unit. Real inputs give antipodal pairs. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}
variable {ι : Type} {a : ι × Bool → ℂ}

open Complex

def paired (a : ι × Bool → ℂ) : ι × Bool → ℂ
  | (p,false) => a (p,false) + a (p,true)*I
  | (p,true) => -1 / (a (p,false) - a (p,true)*I)

theorem recover_pair (E : Subfield ℂ) (hi : I ∈ E) {r s : ℂ}
    (hp : r + s*I ∈ E) (hm : -1 / (r - s*I) ∈ E) : r ∈ E ∧ s ∈ E := by
  have h : r - s*I ∈ E := by
    simpa only [neg_div,one_div,neg_neg,inv_inv] using E.inv_mem (E.neg_mem hm)
  have ht : (2 : ℂ) ∈ E := by simpa only [one_add_one_eq_two] using E.add_mem E.one_mem E.one_mem
  constructor
  · rw [show r = ((r+s*I)+(r-s*I))/2 by ring]
    exact E.div_mem (E.add_mem hp h) ht
  rw [show s = ((r+s*I)-(r-s*I))/(2*I) from
    (eq_div_iff (mul_ne_zero (by norm_num) I_ne_zero)).mpr (by ring)]
  exact E.div_mem (E.sub_mem hp h) (E.mul_mem ht hi)

theorem paired_independent [Finite ι] (ha : AlgebraicIndependent k a) :
    AlgebraicIndependent k (paired a) := by
  let E := fieldOf k (Set.range (paired a))
  have h (i : ι × Bool) : paired a i ∈ E := subset_fieldOf k _ (Set.mem_range_self _)
  have hx : Set.range a ⊆ E := by
    rintro _ ⟨⟨p,b⟩,rfl⟩
    have hp := recover_pair E (imaginary_mem k _) (r := a (p,false)) (s := a (p,true))
      (h (p,false)) (h (p,true))
    cases b
    · exact hp.1
    exact hp.2
  apply (family_rank _ _).mp
  apply le_antisymm
  · apply (trSize_le k (Set.finite_range _)).trans
    rw [← Set.image_univ,← Set.ncard_univ]
    exact Set.ncard_image_le
  rw [← (family_rank k a).mpr ha]
  exact trSize_le_of_subset k (Set.finite_range _) hx

theorem paired_conjugation (hr : Set.range a ⊆ (realBase : Set ℂ))
    (hn : ∀ i, paired a i ≠ 0) (p : ι) (b : Bool) :
    paired a (p,!b) * conjugation (paired a (p,b)) = -1 := by
  have h (i : ι × Bool) := conjugation_fixes.1 (a i) (hr (Set.mem_range_self i))
  have hi : conjugation I = -I := conj_I
  have he : conjugation (paired a (p,false)) = a (p,false) - a (p,true)*I := by
    rw [paired,map_add,map_mul,hi,h,h,mul_neg,sub_eq_add_neg]
  have hf : paired a (p,true) * conjugation (paired a (p,false)) = -1 := by
    change (-1 / (a (p,false) - a (p,true)*I)) * _ = _
    rw [← he]
    exact div_mul_cancel₀ _ (mt conjugation.map_eq_zero_iff.mp (hn _))
  cases b
  · exact hf
  have ht := congrArg (starRingEnd ℂ) hf
  change (starRingEnd ℂ) (paired a (p,true) *
    (starRingEnd ℂ) (paired a (p,false))) = _ at ht
  rw [map_mul,conj_conj,map_neg,map_one,mul_comm] at ht
  exact ht

end FiniteHilbert.BinaryForms.Ordered
