import FiniteHilbert.OperatorReduction
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The truncated quotient measures a kernel of a power of the endomorphism. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}

def quotientEquiv (T : Op K n) (j : ℕ) :
    (Col K n ⧸ lattice T j) ≃ₗ[K] ((Fin n → K) ⧸ range (T^j)) := by
  let f := (range (T^j)).mkQ.comp (evaluate T)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨v,rfl⟩ := (range (T^j)).mkQ_surjective y
    exact ⟨liftVec v,by simp [f,eval_const]⟩
  have hk : ker f = (lattice T j).restrictScalars K := by
    ext u
    rw [mem_ker,Submodule.restrictScalars_mem,mem_iff]
    exact Submodule.Quotient.mk_eq_zero _
  exact (Submodule.quotEquivOfEq _ _ hk.symm).trans (f.quotKerEquivOfSurjective hs)

theorem dimension (T : Op K n) (j : ℕ) :
    finrank K (Col K n ⧸ lattice T j) = finrank K (ker (T^j)) := by
  rw [(quotientEquiv T j).finrank_eq]
  have h₁ := (range (T^j)).finrank_quotient_add_finrank
  have h₂ := (T^j).finrank_range_add_finrank_ker
  omega

end FiniteHilbert.PencilIndex
