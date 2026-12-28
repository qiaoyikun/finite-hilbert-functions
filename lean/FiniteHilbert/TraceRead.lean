import FiniteHilbert.TraceGrid
import FiniteHilbert.MixedFibre

/-! Read and evaluate the finite array over any extension of the input field. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {d n k j : ℕ}
variable {a : ℕ → K} {M : ℕ → ℕ → K} {b : ℕ → L} {G : ℕ → ℕ → L}

def atRoot (B : Grid K) (z : K) (j : ℕ) : K :=
  contract (height B) (entry B 0) (column B j) z

def readVector (d : ℕ) (B : Grid K) (z : K) : Fin (d+1) → K :=
  fun j ↦ if j.val < d then atRoot B z (j.val+1) / atRoot B z 0 else 0

def value (B : Grid K) (z : K) : K :=
  ∑ i ∈ Finset.range (height B + 1), entry B 0 i * z ^ i

theorem atRoot_pack (z : K) (hj : j ≤ d) :
    atRoot (pack d n a M) z j = contract n a (fun k ↦ M k j) z := by
  rw [atRoot,height_pack]
  exact contract_map (RingHom.id K) z (fun _ hj ↦ entry_pack a M hj)
    (fun _ hk ↦ column_pack a M hk hj)

theorem value_pack (q : K[X]) (M : ℕ → ℕ → K) (z : K) :
    value (pack d q.natDegree q.coeff M) z = q.eval z := by
  rw [value,height_pack,eval_eq_sum_range]
  exact Finset.sum_congr rfl fun i hi ↦ congrArg (· * z^i)
    (entry_pack _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

theorem entry_map (φ : K →+* L) (B : Grid K) (k j : ℕ) :
    φ (entry B k j) = entry (send φ B) k j := by
  simp only [entry,send,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases B[k]? with
  | none => simp
  | some t =>
    simp only [Option.map_some,Option.getD_some,List.getElem?_map]
    cases t[j]? <;> simp

theorem atRoot_map (φ : K →+* L) (B : Grid K) (z : K) (j : ℕ) :
    φ (atRoot B z j) = atRoot (send φ B) (φ z) j := by
  rw [atRoot,atRoot,show height (send φ B) = height B by simp [height,send]]
  exact contract_map φ z (fun _ _ ↦ entry_map φ B _ _) (fun _ _ ↦ entry_map φ B _ _)

theorem readVector_map (φ : K →+* L) (d : ℕ) (B : Grid K) (z : K) :
    φ ∘ readVector d B z = readVector d (send φ B) (φ z) := by
  funext j
  simp [readVector,apply_ite φ,atRoot_map]

end FiniteHilbert.Moments
