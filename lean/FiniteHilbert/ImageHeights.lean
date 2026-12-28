import FiniteHilbert.FirstImage

/-!
# The two largest successive drops for an endomorphism
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Flow

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def remainder (D : Module.End ℂ V) (t s : ℂ) : ℕ :=
  finrank ℂ (LinearMap.range (D-t • 1) ⊓ D.eigenspace s : Submodule ℂ V)

variable [FiniteDimensional ℂ V]

theorem widest_plane (S : ℂ → Submodule ℂ V) :
    ∃ t, ∀ s, finrank ℂ (S s) ≤ finrank ℂ (S t) := by
  classical
  let P := fun r : ℕ ↦ ∃ t, finrank ℂ (S t) = r
  have h : P (finrank ℂ (S 0)) := ⟨0,rfl⟩
  obtain ⟨t,ht⟩ := Nat.findGreatest_spec (S 0).finrank_le h
  refine ⟨t,fun s ↦ ?_⟩
  rw [ht]
  exact Nat.le_findGreatest (S s).finrank_le ⟨s,rfl⟩

theorem widest (D : Module.End ℂ V) :
    ∃ t, ∀ s, finrank ℂ (D.eigenspace s) ≤ finrank ℂ (D.eigenspace t) :=
  widest_plane D.eigenspace

theorem widest_pair (D : Module.End ℂ V) [Nontrivial V] :
    ∃ t s : ℂ, D.HasEigenvalue t ∧
      (∀ a, finrank ℂ (D.eigenspace a) ≤ finrank ℂ (D.eigenspace t)) ∧
      (∀ a, remainder D t a ≤ remainder D t s) := by
  obtain ⟨t,ht⟩ := widest D
  obtain ⟨s,hs⟩ := widest_plane (fun a ↦ LinearMap.range (D-t • 1) ⊓ D.eigenspace a)
  refine ⟨t,s,?_,ht,hs⟩
  obtain ⟨a,ha⟩ := D.exists_eigenvalue
  apply Module.End.hasEigenvalue_iff.mpr
  intro he
  have hh := ht a
  rw [he,finrank_bot] at hh
  exact Module.End.hasEigenvalue_iff.mp ha (Submodule.finrank_eq_zero.mp
    (Nat.eq_zero_of_le_zero hh))

theorem remainder_le (D : Module.End ℂ V) (t s : ℂ) :
    remainder D t s ≤ finrank ℂ (D.eigenspace s) :=
  Submodule.finrank_mono inf_le_right

theorem remainder_sum (D : Module.End ℂ V) (t s : ℂ) :
    finrank ℂ (D.eigenspace t) + remainder D t s ≤ finrank ℂ V := by
  rw [Module.End.eigenspace_def,add_comm]
  exact (Nat.add_le_add_right (Submodule.finrank_mono inf_le_left) _).trans_eq
    (D-t • 1).finrank_range_add_finrank_ker

end FiniteHilbert.Terminal.Flow
