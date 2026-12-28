import FiniteHilbert.RecoveredRadical
import FiniteHilbert.FiniteKroneckerTests

/-! Preserve the recovered subspace when all bounded defects stay minimal. -/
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
variable {x y : Classes [1,n,2]} {Z : Projection n 2}
variable {b : ℕ}
variable {p : ℕ}
variable {T E : Submodule ℂ (Vec n)}

def SameRestriction (A Z : Projection n 2) : Prop :=
  ∀ x ∈ recoveredSpace A, ∀ y ∈ recoveredSpace A, tensor Z x y = tensor A x y

theorem stable_space (h : Compression.Decomposition A L H) (hl : BalancedAt L k)
    (hz : Compression.Decomposition Z M R) (he : SameRestriction A Z)
    (hb : ∀ j ≤ (n+1)/2, defect (tensor Z) j ≤ defect (tensor A) j) :
    L.Perm M ∧ recoveredSpace A = recoveredSpace Z := by
  obtain ⟨J,hj,hd,ho⟩ := recovered_radical h
  have ht : OrthogonalTo (tensor Z) J.subtype (recoveredSpace A) := by
    intro x y hy
    exact (he _ (hj x.property) _ hy).trans (ho _ y hy)
  have hi := recovered_codim h
  simp only [total_defect h] at hb
  have hp : L.Perm M := (tests_iff h hz).mp fun j _ hu ↦
    (total_defect h j).trans (ht.sharp hi hd J.subtype_injective hl (hb j hu)).1.symm
  refine ⟨hp,Submodule.eq_of_le_of_finrank_eq
    (ht.perp (tensor_symm Z) hi hd J.subtype_injective hl hb) ?_⟩
  rw [hp.sum_eq] at hi
  exact Nat.add_right_cancel (hi.trans (recovered_codim hz).symm)

end FiniteHilbert.Segre.Kronecker
