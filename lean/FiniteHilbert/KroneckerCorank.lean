import FiniteHilbert.KroneckerKernel

/-! Each projective member of the standard singular block has corank one. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}

def nullity (F : PairMap U) (l : Dual ℂ (Vec 2)) :=
  finrank ℂ (LinearMap.ker (member F l))

theorem leg_nullity (k : ℕ) (hl : l ≠ 0) :
    finrank ℂ (LinearMap.ker (leg k l)) = 1 := by
  have he := (leg k l).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (leg_onto k hl),finrank_top,finrank_prod,finrank_self] at he
  exact Nat.add_left_cancel he

theorem block_nullity (k : ℕ) (hl : l ≠ 0) : nullity (block k) l = 1 := by
  let S := LinearMap.ker (member (block k) l)
  let T := LinearMap.ker (leg k l)
  let e : S ≃ₗ[ℂ] T :=
    { toFun x := ⟨x.val.1,((block_kernel hl _).mp x.property).2⟩
      invFun p := ⟨(p.val,0),(block_kernel hl _).mpr ⟨rfl,p.property⟩⟩
      left_inv x := Subtype.ext (Prod.ext rfl ((block_kernel hl _).mp x.property).1.symm)
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact e.finrank_eq.trans (leg_nullity k hl)

end FiniteHilbert.Segre.Kronecker
