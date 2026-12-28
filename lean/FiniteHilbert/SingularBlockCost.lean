import FiniteHilbert.AdmissibleDecomposition

/-! Count the dimensions consumed by a list, distinguishing its zero indices. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}

theorem cost_cons (k : ℕ) (L : List ℕ) : blockSize (k :: L) = 2*k+1 + blockSize L := by
  simp [blockSize]

theorem cost_eq (L : List ℕ) : blockSize L = L.length + 2 * L.sum := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    rw [cost_cons,ih,List.length_cons,List.sum_cons]
    omega

theorem cost_lower (L : List ℕ) : 3 * L.length ≤ blockSize L + 2 * L.count 0 ∧
    (3 * L.length = blockSize L + 2 * L.count 0 ↔ ∀ k ∈ L, k ≤ 1) := by
  induction L with
  | nil => simp [blockSize]
  | cons k L ih =>
    rw [List.length_cons,cost_cons,List.count_cons]
    simp only [beq_iff_eq,List.forall_mem_cons]
    rw [← ih.2]
    split <;> omega

theorem cost_zero : blockSize L = 0 ↔ L = [] := by
  rw [cost_eq]
  simp only [Nat.add_eq_zero,List.length_eq_zero_iff]
  exact ⟨And.left,by rintro rfl; decide⟩

theorem cost_one : blockSize L = 1 ↔ L = [0] := by
  cases L with
  | nil => decide
  | cons k L =>
    rw [cost_cons,List.cons.injEq,← cost_zero]
    omega

end FiniteHilbert.Segre.Kronecker
