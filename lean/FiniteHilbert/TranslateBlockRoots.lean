import FiniteHilbert.RegularBlockHyperplane
import FiniteHilbert.KroneckerOutput

/-! Create translated interpolation roots by changing inputs on one block. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {m n r k : ℕ} {B : Projection m 2} {A Z : Projection n 2} {H : Projection r 2}
variable {I J : Submodule ℂ (Vec m)} {N : Blocks ℂ} {t : ℂ} {L : List ℕ}
variable {l : Dual ℂ (Vec 2)}
variable {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {F : PairMap U} {G : PairMap V} {S T : Finset ℂ}

def ShowsRoots (F : PairMap U) (S : Finset ℂ) :=
  Regular F first ∧ ∀ t ∈ S, ¬ Regular F (atSlope t)

def translatedNodes (k : ℕ) (c : ℂ) : Finset ℂ :=
  Finset.univ.image fun i ↦ nodes k i + c

theorem translated_trim (k : ℕ) (c : ℂ) :
    ∃ a : (Vec k × Vec k) →ₗ[ℂ] ChainSpace k,
      ShowsRoots ((block k).compl₁₂ a a) (translatedNodes k c) := by
  obtain ⟨w,hw,hw'⟩ := from_coeff (a := 1) (b := 0) (c := c) (d := 1) (by simp)
  obtain ⟨e,he⟩ := output_block w k
  let a := e.toLinearMap.comp (trim k)
  let F := (block k).compl₁₂ a a
  have ha (x y) : F x y = w (trimmed k x y) := (he (trim k x) (trim k y)).symm
  have hf : member F first = member (trimmed k) first := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    rw [member_apply,member_apply,ha]
    change w _ 0 = trimmed k x y 0
    rw [hw,one_mul,zero_mul,add_zero]
  refine ⟨a,?_,?_⟩
  · change Function.Bijective (member F first)
    rw [hf]
    exact trim_first k
  intro t ht
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
  have hh : member F (atSlope (nodes k i + c)) = member (trimmed k) (atSlope (nodes k i)) := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    rw [member_apply,member_apply,ha,atSlope_apply,atSlope_apply,hw,hw']
    ring
  change ¬ Function.Bijective (member F _)
  rw [hh]
  exact trim_node i

end FiniteHilbert.Segre.Kronecker
