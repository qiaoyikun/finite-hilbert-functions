import FiniteHilbert.QuadraticCost
import FiniteHilbert.LayerCollision
import FiniteHilbert.LeadingLayer

/-!
# Plane counts from the first two quadratic image drops
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

variable {n : ℕ} {T : Square n} {a : ℂ}

variable {H : HF} {r q c b u z k N : ℕ}

theorem triple_saving (hl : Layers u r q c)
    (hr : 3 ≤ r) (hq : 3 ≤ q) (hn : 4 ≤ n) (hs : r+q = monomialCount n 2)
    (hu : u+n ≤ r+q) (hz : 0 < z) (ht : 2*(k+2*u)+z ≤ 4*(r+q)+2) :
    k+c ≤ r*q := by
  have h₀ := twice n
  have h₁ : 16 ≤ n^2 := by nlinarith
  have := hl.three hr hq (by omega) (by omega)
  omega

theorem pencil_saving {v : ℕ} (hl : Leading u v r q c)
    (hm : min r q = 2) (hv : v ≤ u) (hz : 0 < z)
    (ht : 2*(k+2*u)+z ≤ 4*(r+q)+2) (he : k+u+v+2 ≤ 2*(r+q)+b) :
    k+c ≤ r*q+b := by
  have hs : r*q + 4 = 2*(r+q) := by
    rcases show r = 2 ∨ q = 2 by omega with rfl|rfl
    · omega
    rw [mul_comm]
    omega
  rcases hl.pencil hm hv with h|h <;> omega

end FiniteHilbert.Terminal.Quadrics
