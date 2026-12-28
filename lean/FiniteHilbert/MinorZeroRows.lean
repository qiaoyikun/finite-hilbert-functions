import FiniteHilbert.MinorForms

/-! Vanishing from a bound on the number of nonzero rows. -/
noncomputable section
open HilbertModality Module Matrix
namespace FiniteHilbert.SymSq.Minors

theorem zero_rows {n q k : ℕ} {A : Projection n q} {z : Dual ℂ (Vec q)}
    (S : Finset (Fin n)) (hk : S.card < k)
    (hz : ∀ i ∉ S, ∀ j : Fin n, z (tensor A (basisVector i) (basisVector j)) = 0)
    (F : Forms q) (h : F ∈ system A k) : F z = 0 := by
  suffices system A k ≤ LinearMap.ker (LinearMap.proj z : Forms q →ₗ[ℂ] ℂ) from this h
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨X,Y⟩,rfl⟩
  apply of_basis (Y := Y) (A := A)
  intro I hI
  obtain ⟨i,hi⟩ : ∃ i, I i ∉ S := by
    by_contra! hn
    have hh : Finset.univ.image I ⊆ S := by
      intro a ha; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha; exact hn i
    have hc := Finset.card_le_card hh
    rw [Finset.card_image_of_injective _ hI,Finset.card_univ,Fintype.card_fin] at hc
    exact hk.not_ge hc
  have he : z.comp (tensor A (basisVector (I i))) = 0 := by
    apply (Pi.basisFun ℂ (Fin n)).ext
    intro j
    rw [Pi.basisFun_apply]
    exact hz (I i) hi j
  change Minors.minor A (basisVector ∘ I) Y z = 0
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  exact DFunLike.congr_fun he (Y j)

end FiniteHilbert.SymSq.Minors
