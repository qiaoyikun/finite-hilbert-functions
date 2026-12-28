import FiniteHilbert.MinorWeight
import Mathlib.Data.ENat.Basic

/-! The common order in the extended naturals, including the zero subspace. -/
noncomputable section
open HilbertModality Module Polynomial
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

open scoped ENat

def commonOrder (t : ℂ) (M : Submodule ℂ (Forms 2)) : ℕ∞ :=
  ⨅ i : ℕ, ⨅ (_ : ¬ M ≤ localSpace t 0 (i+1)), (i : ℕ∞)

theorem commonOrder_bot (t : ℂ) : commonOrder t ⊥ = ⊤ := by
  simp [commonOrder]

theorem le_commonOrder {M : Submodule ℂ (Forms 2)} {t : ℂ}
    (hp : M ≤ localSpace t 0 0) (r : ℕ) :
    (r : ℕ∞) ≤ commonOrder t M ↔ M ≤ localSpace t 0 r := by
  simp only [commonOrder,le_iInf_iff,ENat.coe_le_coe]
  constructor
  · intro h
    cases r with
    | zero => exact hp
    | succ a => exact by_contra fun hn ↦ (Nat.not_succ_le_self a) (h a hn)
  intro h i hi
  by_contra! hn
  exact hi (h.trans (local_mono t 0 hn))

theorem weighted_order {M : Submodule ℂ (Forms 2)} {t : ℂ}
    (hp : M ≤ localSpace t 0 0) (e r : ℕ) :
    M ≤ localSpace t e r ↔ (r : ℕ∞) ≤ (e : ℕ∞) + commonOrder t M := by
  rw [unweight,← le_commonOrder hp,ENat.coe_sub,tsub_le_iff_right,add_comm]

end FiniteHilbert.SymSq.Minors
