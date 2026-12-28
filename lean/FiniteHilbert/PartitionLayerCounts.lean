import FiniteHilbert.CyclicPairRange
import FiniteHilbert.PartitionPairs

/-! Count the one- and two-root classes separately by partition numbers. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}

def partCount (n : ℕ) := Fintype.card (Nat.Partition n)

theorem partCount_pos (n : ℕ) : 0 < partCount n := Fintype.card_pos

theorem partCount_one : partCount 1 = 1 := Fintype.card_unique

theorem count_range {A B : Type*} [Fintype A] {g : A → B} (hi : Function.Injective g) :
    (Set.range g).ncard = Fintype.card A := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.ofInjective g hi).symm

theorem one_count (n : ℕ) :
    (Set.range (oneNode (n := n))).ncard = partCount n - 1 := by
  rw [count_range (one_injective n)]
  unfold NonColumn partCount
  rw [Fintype.card_subtype_compl (fun P ↦ P = columnPartition n)]
  simp

theorem duo_count_ne (hm : 0 < m) (hr : 0 < r) (hs : m+r = n) (hne : m ≠ r) :
    (Set.range (Function.uncurry (duoNode hm hr hs))).ncard = partCount m * partCount r := by
  rw [count_range (show Function.Injective (Function.uncurry (duoNode hm hr hs)) from
    (orderedPair hm hr hs hne).injective),Fintype.card_prod]
  rfl

theorem duo_count_eq (hm : 0 < m) (hs : m+m = n) :
    (Set.range (Function.uncurry (duoNode hm hm hs))).ncard = (partCount m + 1).choose 2 := by
  have he : Set.range (Function.uncurry (duoNode hm hm hs)) = Set.range (unorderedPair hm hs) := by
    ext x
    constructor
    · rintro ⟨⟨P,Q⟩,rfl⟩
      exact ⟨s(P,Q),rfl⟩
    rintro ⟨p,rfl⟩
    induction p using Sym2.ind with | _ P Q => exact ⟨(P,Q),rfl⟩
  rw [he,count_range (unorderedPair hm hs).injective,Sym2.card]
  rfl

end FiniteHilbert.Segre.Collision
