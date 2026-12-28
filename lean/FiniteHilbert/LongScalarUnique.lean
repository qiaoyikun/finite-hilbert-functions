import FiniteHilbert.LongScalarStandardTable

/-! A unique rational coefficient list for each complex class that has an integral form. -/
open HilbertModality hiding X
open FiniteHilbert.Dense
namespace FiniteHilbert.LongScalar

variable {n d e : ℕ} {a b : ℕ → ℚ}
variable (hd : 2 ≤ d) (hl : d < e)


theorem standard_entries (n : ℕ) (a : ℕ → ℚ) :
    entries (standard n a) = canonical n a := by
  funext i
  rw [standard,entries,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  split
  · rfl
  rename_i h
  rw [canonical_spec,if_neg (show ¬ i ≤ last n a from fun h' ↦
    h (Nat.lt_succ_of_le (h'.trans (last_le _ _))))]
  rfl

theorem stable (n : ℕ) (a : ℕ → ℚ) :
    standard n (entries (standard n a)) = standard n a := by
  rw [standard_entries,← canonical_eq,canonical_idem (Rat.castHom ℂ)]

def NormalList (n : ℕ) (t : List ℚ) : Prop := standard n (entries t) = t

theorem NormalList.length {t : List ℚ} (h : NormalList n t) : t.length = n+1 := by
  exact (congrArg List.length h.symm).trans List.length_ofFn

include hd hl in
theorem unique_list (A : Classes (hilbert d e)) :
    Descent.HasForm ℤ A ↔ ∃! t : List ℚ, NormalList (d-2) t ∧
      (tableReport d e (entries t)).table.Represents A := by
  constructor
  · intro h
    obtain ⟨t,_,ht⟩ := (standard_table_exists hd hl A).mp h
    refine ⟨standard (d-2) (entries t),⟨stable _ _,?_⟩,?_⟩
    · rw [standard_entries]
      exact ht
    rintro s ⟨hs,h'⟩
    have he := (table_correct hd hl (entries s)).unique h'
    have hf := (standard_correct hd hl (entries t)).unique ht
    exact hs.symm.trans ((standard_rational hd hl).mpr (he.trans hf.symm))
  rintro ⟨_,⟨_,h⟩,_⟩
  exact Descent.hasForm_of_sparse h

end FiniteHilbert.LongScalar
