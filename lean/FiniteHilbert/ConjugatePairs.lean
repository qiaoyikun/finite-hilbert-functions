import FiniteHilbert.PairedCoordinates

/-! Conjugate pairs in place of antipodal pairs. The two
parametrizations are birational over the Gaussian rationals. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}
variable {ι κ : Type}
open Complex
variable {a : ι × Bool → ℂ}

def linearPairs (a : ι × Bool → ℂ) : ι × Bool → ℂ
  | (p,false) => a (p,false) + a (p,true)*I
  | (p,true) => a (p,false) - a (p,true)*I

theorem linear_independent [Finite ι] (ha : AlgebraicIndependent k a) :
    AlgebraicIndependent k (linearPairs a) := by
  let E := fieldOf k (Set.range (linearPairs a))
  have h (i : ι × Bool) : linearPairs a i ∈ E := subset_fieldOf k _ (Set.mem_range_self _)
  have hx : Set.range (paired a) ⊆ E := by
    rintro _ ⟨⟨p,_|_⟩,rfl⟩
    · exact h (p,false)
    exact E.div_mem (E.neg_mem E.one_mem) (h (p,true))
  apply (family_rank _ _).mp
  apply le_antisymm
  · apply (trSize_le k (Set.finite_range _)).trans
    rw [← Set.image_univ,← Set.ncard_univ]
    exact Set.ncard_image_le
  rw [← (family_rank _ _).mpr (paired_independent ha)]
  exact trSize_le_of_subset k (Set.finite_range _) hx

theorem linear_conjugation (hr : Set.range a ⊆ (realBase : Set ℂ)) (p : ι) (b : Bool) :
    linearPairs a (p,!b) = conjugation (linearPairs a (p,b)) := by
  have h (i : ι × Bool) := conjugation_fixes.1 (a i) (hr (Set.mem_range_self i))
  have hi : conjugation I = -I := conj_I
  cases b <;> simp only [linearPairs,map_add,map_neg,map_mul,h,hi,mul_neg,sub_eq_add_neg,neg_neg,
    Bool.not_false,Bool.not_true]

theorem linear_continuous :
    Continuous (fun a : ι × Bool → ℝ ↦ linearPairs (ofReal ∘ a)) := by
  apply continuous_pi
  rintro ⟨p,_|_⟩ <;> simp only [linearPairs,Function.comp_apply] <;> fun_prop

end FiniteHilbert.BinaryForms.Ordered
