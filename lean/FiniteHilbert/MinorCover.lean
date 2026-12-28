import FiniteHilbert.MinorSupport

/-! A cover for the nonzero entries of the tensor bounds all its minor spaces. -/
noncomputable section
open HilbertModality Module Matrix
namespace FiniteHilbert.SymSq.Minors

theorem system_cover {n q k : ℕ} {A : Projection n q}
    (S T : Finset (Fin n)) (hk : S.card + T.card < k)
    (hz : ∀ i ∉ S, ∀ j ∉ T, tensor A (basisVector i) (basisVector j) = 0) :
    system A k = ⊥ := by
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨X,Y⟩,rfl⟩
  apply of_basis (Y := Y) (A := A)
  intro I hi
  rw [minor_symm]
  apply of_basis
  intro J hj
  rw [minor_symm,Submodule.mem_bot]
  funext z
  apply det_cover S T hk hi hj
  intro i j hs ht
  simp [hz _ hs _ ht]

end FiniteHilbert.SymSq.Minors
