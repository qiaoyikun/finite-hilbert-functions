import FiniteHilbert.FixedMixedComparison
import FiniteHilbert.DeterminantFiberTable

/-! The local table on a determinant fiber is an order test. -/
noncomputable section
open HilbertModality Module LinearMap Filter FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.SymSq.Fixed

open Minors Segre Segre.Deformation
variable {n k : ℕ} {A B : Projection n 2} {L M : Segre.Blocks ℂ}

open Segre.LocalTest
variable {D : Projection n 2} {S : Finset ℂ} {mode : ℂ → Bool}
  {X : Σ _ : ℂ, ℕ}

theorem fiber_iff (U V : Fiber D) (mode : ℂ → Bool)
    (hs : ∀ t, t ∈ S ↔ determinant D (point t (-1)) = 0) :
    Limit U.pencil V.pencil ↔
      ∀ X ∈ queries D S, value U mode X ≤ value V mode X := by
  rw [mixed_iff U.regular V.regular mode]
  constructor
  · rintro h ⟨t,j⟩ hj
    obtain ⟨ht,hj,hb⟩ := query_mem.mp hj
    have hv := (h t ((U.roots t).mpr ((hs t).mp ht))).2
    rw [← U.orders t] at hb
    simp only [value,entryAt]
    split at hv <;> rename_i he <;> simp only [he,if_true,if_false] <;> exact hv j hj hb
  intro h t ht
  refine ⟨(U.orders t).trans (V.orders t).symm,?_⟩
  have hh (j) (hj : 1 ≤ j) (hb : 2*j ≤ orderAt U.pencil t n) :=
    h ⟨t,j⟩ (query_mem.mpr ⟨(hs t).mpr ((U.roots t).mp ht),hj,by rwa [U.orders] at hb⟩)
  split <;> rename_i he <;> simpa [value,entryAt,he] using hh

end FiniteHilbert.SymSq.Fixed
