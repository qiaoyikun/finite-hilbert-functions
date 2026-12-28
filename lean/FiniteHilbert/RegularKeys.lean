import FiniteHilbert.PartitionNames
import FiniteHilbert.TwoRootEquality

/-! Canonical vertex names for the regular diagrams of cyclic pairs and simple pencils. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {m n r : ℕ} {l k l' k' : List ℕ} {S T : NonColumn n}
  {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}

inductive RegKey where
  | simple
  | one (l : List ℕ)
  | duo (l k : List ℕ)
  deriving DecidableEq, Repr

def pairKey (l k : List ℕ) : RegKey := .duo (min l k) (max l k)

theorem pairKey_comm (l k : List ℕ) : pairKey l k = pairKey k l := by
  rw [pairKey,pairKey,min_comm,max_comm]

theorem pairKey_eq : pairKey l k = pairKey l' k' ↔
    l = l' ∧ k = k' ∨ l = k' ∧ k = l' := by
  constructor
  · rcases le_total l k with h|h <;> rcases le_total l' k' with e|e
    · simp [pairKey,min_eq_left h,max_eq_right h,min_eq_left e,max_eq_right e]; tauto
    · simp [pairKey,min_eq_left h,max_eq_right h,min_eq_right e,max_eq_left e]; tauto
    · simp [pairKey,min_eq_right h,max_eq_left h,min_eq_left e,max_eq_right e]; tauto
    · simp [pairKey,min_eq_right h,max_eq_left h,min_eq_right e,max_eq_left e]; tauto
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · rfl
  exact pairKey_comm _ _

def singleKey (S : NonColumn n) := RegKey.one (descending S.val)

theorem singleKey_injective (n : ℕ) : Function.Injective (singleKey (n := n)) :=
  fun _ _ h ↦ Subtype.ext (descending_injective n (RegKey.one.inj h))

def duoKey (P : Nat.Partition m) (Q : Nat.Partition r) :=
  pairKey (descending P) (descending Q)

theorem descending_eq_parts :
    descending P = descending Q ↔ P.parts = Q.parts := by
  constructor
  · intro h; rw [← descending_coe,← descending_coe Q,h]
  intro h; rw [descending,descending,h]

theorem duoKey_eq (hm : 0 < m) (hr : 0 < r) (hs : m+r = n) :
    duoKey P Q = duoKey P' Q' ↔ duoNode hm hr hs P Q = duoNode hm hr hs P' Q' := by
  rw [duoKey,duoKey,pairKey_eq,duo_eq_iff,(descending_injective m).eq_iff,
    (descending_injective r).eq_iff,descending_eq_parts,descending_eq_parts]

end FiniteHilbert.Segre.Collision
