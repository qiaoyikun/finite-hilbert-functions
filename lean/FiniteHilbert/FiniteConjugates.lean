import FiniteHilbert.ConjugateBasic

/-!
# Finitely many conjugates suffice on a principal open
-/

noncomputable section
open HilbertModality MvPolynomial
namespace FiniteHilbert.Parameters

variable {ι : Type} [Fintype ι]

theorem finite_nonvanishing {κ : Type} (P : κ → MvPolynomial ι ℂ) :
    ∃ t : Finset κ, ∀ x : ι → ℂ, (∃ i, eval x (P i) ≠ 0) →
      ∃ i : t, eval x (P i.val) ≠ 0 := by
  let I (j : κ) := Ideal.span {P j}
  have hc := (Submodule.fg_iff_compact (⨆ j, I j)).mp (IsNoetherian.noetherian _)
  obtain ⟨t,ht⟩ := hc.exists_finset_of_le_iSup _ I le_rfl
  refine ⟨t,?_⟩
  rintro x ⟨i,hi⟩
  by_contra! he
  have h : (⨆ j, I j) ≤ RingHom.ker (eval x) :=
    ht.trans (iSup_le fun j ↦ iSup_le fun hj ↦
      (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (he ⟨j,hj⟩)))
  exact hi (RingHom.mem_ker.mp ((Ideal.span_singleton_le_iff_mem _).mp
    ((le_iSup I i).trans h)))

theorem finite_someConjugate (k : Subfield ℂ) (B : Set ℂ) (p : MvPolynomial ι ℂ) :
    ∃ t : Finset {σ : ℂ ≃+* ℂ // Fixes k B σ}, ∀ x ∈ someConjugate k B p,
      ∃ σ : t, eval (σ.val.val ∘ x) p ≠ 0 := by
  obtain ⟨t,ht⟩ := finite_nonvanishing (fun σ : {σ : ℂ ≃+* ℂ // Fixes k B σ} ↦
    map (σ.val.symm : ℂ →+* ℂ) p)
  refine ⟨t,?_⟩
  rintro x ⟨σ,hσ,hx⟩
  obtain ⟨τ,he⟩ := ht x ⟨⟨σ,hσ⟩,mt (eval_conjugate_zero p σ x).mp hx⟩
  exact ⟨τ,mt (eval_conjugate_zero p τ.val.val x).mpr he⟩

end FiniteHilbert.Parameters
