import FiniteHilbert.ClosedQuadraticRanks
import FiniteHilbert.ConstructibleLocus

/-! Both the exact normal rank and the exact active dimension define locally closed sets. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence
namespace FiniteHilbert.Segre.Kronecker

variable {n m q p b : ℕ} {A : Projection n q} {B : Projection m p}
variable {x y : Classes [1,n,q]} {z : Classes [1,m,p]}
open scoped Classical

theorem exact_locallyClosed {X : Type*} [TopologicalSpace X] (f : X → ℕ)
    (h : ∀ i, IsClosed {x | f x ≤ i}) (i : ℕ) : IsLocallyClosed {x | f x = i} := by
  cases i with
  | zero => simpa only [Nat.le_zero] using (h 0).isLocallyClosed
  | succ i =>
    have he : {x | f x = i+1} = {x | f x ≤ i}ᶜ ∩ {x | f x ≤ i+1} := by
      ext x
      simp only [Set.mem_inter_iff,Set.mem_compl_iff,Set.mem_setOf_eq]
      omega
    exact ⟨_,_,(h i).isOpen_compl,h (i+1),he⟩

theorem rank_locallyClosed (n q b m : ℕ) :
    IsLocallyClosed {x : Classes [1,n,q] | normalRank x = b ∧ activeDim x = m} :=
  (exact_locallyClosed normalRank (normal_closed n q) b).inter
    (exact_locallyClosed activeDim (active_closed n q) m)

def rankStratum (n b m : ℕ) :=
  {x : Classes [1,n,2] | normalRank x = b ∧ activeDim x = m}

theorem rank_constructible (n b m : ℕ) : Moduli.Constructible (rankStratum n b m) :=
  Moduli.constructible_locallyClosed (rank_locallyClosed n 2 b m)

end FiniteHilbert.Segre.Kronecker
