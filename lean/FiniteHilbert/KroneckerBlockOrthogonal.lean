import FiniteHilbert.KroneckerBasicRelation
import FiniteHilbert.KroneckerOrthogonal

/-! Annihilating the first relation selects the whole isotropic side of a block. -/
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
variable {p : ℕ}

theorem block_isotropic {u v : ChainSpace k} (hu : u.2 = 0) (hv : v.2 = 0) :
    block k u v = 0 := by
  simp [block_apply,chainValue,cross,hu,hv]

theorem block_perp (hp : k+1 ≤ p) (u : ChainSpace k) :
    u ∈ rowPerp (block k) p ↔ u.2 = 0 := by
  constructor
  · intro h
    funext i
    have he := h _ hp _ (basic_relation k) i.castSucc
    rw [basic_node] at he
    have hz := congrArg first he
    rw [block_pair] at hz
    simp only [leg_basis,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,map_zero] at hz
    exact (coord_test u.2 i).symm.trans
      ((Finset.sum_congr rfl fun j _ ↦ mul_comm _ _).trans hz)
  intro hu j _ x hx i
  exact block_isotropic hu ((block_kernel (slope_ne _) _).mp (hx.1 i)).1

theorem perp_isotropic (hp : k+1 ≤ p) {u v : ChainSpace k}
    (hu : u ∈ rowPerp (block k) p) (hv : v ∈ rowPerp (block k) p) :
    block k u v = 0 :=
  block_isotropic ((block_perp hp _).mp hu) ((block_perp hp _).mp hv)

end FiniteHilbert.Segre.Kronecker
