import FiniteHilbert.KroneckerBalance

/-! Identify the relations of one block with the kernel of its row sum. -/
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

def extract (x : relations (block k) j) : Choices k j :=
  fun i ↦ ⟨(x.val i).1,((block_kernel (slope_ne _) _).mp (x.property.1 i)).2⟩

theorem extract_zero (x : relations (block k) j) : balance k j (extract x) = 0 := by
  have he := ((block_kernel first_ne _).mp x.property.2).2
  rw [Prod.fst_sum] at he
  rw [balance_apply]
  exact he

theorem choices_relation (x : Choices k j) (hx : balance k j x = 0) :
    (fun i ↦ ((x i).val,(0 : Vec k))) ∈ relations (block k) j := by
  refine ⟨fun i ↦ (block_kernel (slope_ne _) _).mpr ⟨rfl,(x i).property⟩,
    (block_kernel first_ne _).mpr ?_⟩
  rw [Prod.snd_sum,Prod.fst_sum,Finset.sum_const_zero]
  exact ⟨rfl,(balance_apply x).symm.trans hx⟩

def relationEquiv (k j : ℕ) :
    relations (block k) j ≃ₗ[ℂ] LinearMap.ker (balance k j) where
  toFun x := ⟨extract x,extract_zero x⟩
  invFun y := ⟨_,choices_relation y.val y.property⟩
  left_inv x := Subtype.ext (funext fun i ↦ Prod.ext rfl
    ((block_kernel (slope_ne _) _).mp (x.property.1 i)).1.symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem block_defect_eq (k j : ℕ) :
    defect (block k) j = finrank ℂ (LinearMap.ker (balance k j)) :=
  (relationEquiv k j).finrank_eq

end FiniteHilbert.Segre.Kronecker
