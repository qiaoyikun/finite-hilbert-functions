import FiniteHilbert.RankedCut
import FiniteHilbert.MinorMaximum

/-! Residual lengths compute the orders of all determinantal divisors. -/
noncomputable section
open HilbertModality Module Equiv
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n k : ℕ} {L : Blocks ℂ} {A : Projection n 2}
open SymSq.Minors
variable {rows : List (Blocks ℂ)}

theorem Ranked.order (hr : Ranked rows) (he : L.Perm rows.flatten)
    (h : Regular (tensor A) first) (hl : Records (op h) L)
    (t : ℂ) (hk : k ≤ n) :
    orderAt A t k = total (rows.drop (n-k)).flatten t := by
  have hp (j : ℕ) : profile L t j = profile rows.flatten t j := (he.map _).sum_eq
  have pair := profile_pair h hl t
  apply le_antisymm
  · obtain ⟨j,_,hj⟩ := pair.contact hk
    have hle := hr.cut_le (n-k) t j
    rw [hp] at hj
    omega
  have hu := pair.upper hk (maxAt (rows.drop (n-k)).flatten t)
  rw [hp,hr.cut_eq (n-k) t] at hu
  exact Nat.le_of_add_le_add_left hu

end FiniteHilbert.Segre.Collision
