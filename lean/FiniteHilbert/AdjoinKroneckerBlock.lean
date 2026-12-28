import FiniteHilbert.IntrinsicKroneckerBlock

/-! Construct a pair with any prescribed list and regular residual. -/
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

theorem add_block (H : Projection r 2) (hd : n = r + 2*k+1) :
    ∃ A : Projection n 2, SplitBlock A k H := by
  have hs (x y) : orth (block k) (tensor H) x y = orth (block k) (tensor H) y x :=
    congrArg₂ (· + ·) (block_symm _ _) (tensor_symm H _ _)
  have he : finrank ℂ (ChainSpace k × Vec r) = n := by
    rw [finrank_prod,chain_dim]
    simp only [Vec,finrank_pi,Fintype.card_fin]
    omega
  obtain ⟨A,hA⟩ := realize_pair hs he
  exact ⟨A,split_iff.mpr hA⟩

theorem realize_list (hr : ¬ SingularPencil.Singular H) (hd : n = r + blockSize L) :
    ∃ A : Projection n 2, Compression.Decomposition A L H := by
  induction L generalizing n with
  | nil =>
    simp only [blockSize,List.map_nil,List.sum_nil,add_zero] at hd
    subst n
    exact ⟨H,.done hr⟩
  | cons k L ih =>
    rw [show blockSize (k :: L) = 2*k+1+blockSize L by simp [blockSize]] at hd
    obtain ⟨B,hb⟩ := ih rfl
    obtain ⟨A,ha⟩ := add_block (n := n) (k := k) B (by omega)
    exact ⟨A,.step ha hb⟩

end FiniteHilbert.Segre.Kronecker
