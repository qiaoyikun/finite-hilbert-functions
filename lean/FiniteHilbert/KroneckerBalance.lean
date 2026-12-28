import FiniteHilbert.KroneckerRelations

/-! Use one scalar kernel choice per node and sum the first coordinates of their rows. -/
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

abbrev Choices (k j : ℕ) :=
  (i : Fin j) → LinearMap.ker (leg k (atSlope (nodes j i)))

theorem choices_dim (k j : ℕ) : finrank ℂ (Choices k j) = j := by
  unfold Choices
  rw [finrank_pi_fintype]
  simp only [leg_nullity _ (slope_ne _),Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one]

def balance (k j : ℕ) : Choices k j →ₗ[ℂ] Vec k :=
  (leg k first).comp (LinearMap.lsum ℂ
    (fun i ↦ ↥(LinearMap.ker (leg k (atSlope (nodes j i))))) ℂ
    (fun i ↦ (LinearMap.ker (leg k (atSlope (nodes j i)))).subtype))

theorem balance_apply (x : Choices k j) : balance k j x = leg k first (∑ i, (x i).val) := by
  simp only [balance,LinearMap.comp_apply,lsum_apply,LinearMap.sum_apply,proj_apply,
    Submodule.subtype_apply]

theorem balance_single (i : Fin j) (p : LinearMap.ker (leg k (atSlope (nodes j i)))) :
    balance k j (Pi.single i p) = leg k first p.val := by
  rw [balance,LinearMap.comp_apply,LinearMap.lsum_piSingle]
  rfl

end FiniteHilbert.Segre.Kronecker
