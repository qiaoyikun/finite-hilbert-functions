import FiniteHilbert.LocalBlockSeparation
import FiniteHilbert.FiniteMixedTable

/-! Pass from the replaced record to entries of the finite table. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
open FiniteHilbert.RegularPencil FiniteHilbert.Congruence FiniteHilbert.SingularPencil
namespace FiniteHilbert.Segre.LocalTest

variable {n k b : ℕ} {A B D : Projection n 2} {x y : Classes [1,n,2]}
variable {P Q : Blocks ℂ} {t z : ℂ} {L M : List ℕ} {mode : ℂ → Bool}

theorem same_determinant (h : Regular (tensor A) first) (g : Regular (tensor D) first)
    (hl : Records (op h) (replace P t L)) (hp : Records (op g) P)
    (hs : Shape (size P) (total P t) L) : system A n = system D n := by
  apply (system_eq_iff h g le_rfl le_rfl).mpr
  intro z
  rw [← coe_orderAt h z le_rfl,← coe_orderAt g z le_rfl,order_total h hl,order_total g hp,
    hs.total_eq]

theorem local_pair (h : Regular (tensor A) first) (hl : Records (op h) (replace P t L)) :
    PencilIndex.MinimumPair n (orderAt A t) (steps L) := by
  rw [← funext (replace_profile P t L)]
  exact profile_pair h hl t

theorem local_entry (h : Regular (tensor A) first) (hl : Records (op h) (replace P t L))
    (mode : ℂ → Bool) (i : ℕ) :
    entryAt h mode t i = readEntry (mode t) n L (orderAt A t) i := by
  rw [entryAt,readEntry,← hl.eqn,replace_profile]

theorem foreign_entry (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (hl : Records (op h) (replace P t L)) (hm : Records (op g) (replace P t M))
    (mode : ℂ → Bool) (hz : z ≠ t) (i : ℕ) : entryAt h mode z i = entryAt g mode z i := by
  have he (j) := (replace_other P hz L j).trans (replace_other P hz M j).symm
  rw [entryAt,entryAt,← hl.eqn,← hm.eqn,he]
  rw [(profile_pair h hl z).agree (profile_pair g hm z) (Nat.sub_le n i) he]

end FiniteHilbert.Segre.LocalTest
