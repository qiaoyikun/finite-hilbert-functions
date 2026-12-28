import FiniteHilbert.PermuteSingularBlocks
import FiniteHilbert.ChangeDecompositionOutputs

/-! Lift congruence of residuals through any common multiset of singular blocks. -/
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

theorem same_list (h : Compression.Decomposition A L H)
    (h' : Compression.Decomposition B L R) (hc : Congruent (tensor H) (tensor R)) :
    Congruent (tensor A) (tensor B) := by
  induction h generalizing m with
  | done _ =>
    cases h' with
    | done _ => exact hc
  | step hk _ ih =>
    cases h' with
    | step hk' h' =>
      exact ((split_iff.mp hk).trans
        ((Congruent.refl _).sum (ih h' hc))).trans (split_iff.mp hk').symm

theorem match_lists (h : Compression.Decomposition A L H)
    (h' : Compression.Decomposition B M R) (hp : L.Perm M)
    (hc : Congruent (tensor H) (tensor R)) : Congruent (tensor A) (tensor B) :=
  same_list (permute h hp) h' hc

def Equivalent (F : PairMap U) (G : PairMap V) : Prop :=
  ∃ w : Vec 2 ≃ₗ[ℂ] Vec 2, Congruent (outputs w F) G

theorem lift_equivalence (h : Compression.Decomposition A L H)
    (h' : Compression.Decomposition B M R) (hp : L.Perm M)
    (hc : Equivalent (tensor H) (tensor R)) : Equivalent (tensor A) (tensor B) := by
  obtain ⟨w,hw⟩ := hc
  exact ⟨w,match_lists (change_decomposition w h) h' hp hw⟩

end FiniteHilbert.Segre.Kronecker
