import FiniteHilbert.MinorForms

/-! A combinatorial bound for a minor using any cover by rows and columns. -/
noncomputable section
open HilbertModality Module Matrix
namespace FiniteHilbert.SymSq.Minors

theorem outside {n m k : ℕ} {I : Fin k → Fin n} {J : Fin k → Fin m}
    (S : Finset (Fin n)) (T : Finset (Fin m)) (hk : S.card + T.card < k)
    (hi : Function.Injective I) (hj : Function.Injective J) :
    ∃ i, I i ∉ S ∧ J i ∉ T := by
  by_contra! h
  let f : Fin k → S ⊕ T := fun i ↦ if a : I i ∈ S then .inl ⟨I i,a⟩ else .inr ⟨J i,h i a⟩
  have hf : Function.Injective f := by
    intro i j he
    by_cases a : I i ∈ S <;> by_cases b : I j ∈ S <;> simp [f,a,b] at he
    · exact hi he
    · exact hj he
  have := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe] at this
  exact hk.not_ge this

theorem det_cover {n m k : ℕ} {I : Fin k → Fin n} {J : Fin k → Fin m}
    (S : Finset (Fin n)) (T : Finset (Fin m)) (hk : S.card + T.card < k)
    (hi : Function.Injective I) (hj : Function.Injective J)
    (M : Matrix (Fin k) (Fin k) ℂ) (hz : ∀ i j, I i ∉ S → J j ∉ T → M i j = 0) :
    M.det = 0 := by
  rw [Matrix.det_apply']
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  obtain ⟨i,hs,ht⟩ := outside S T hk (hi.comp σ.injective) hj
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (hz _ _ hs ht))

end FiniteHilbert.SymSq.Minors
