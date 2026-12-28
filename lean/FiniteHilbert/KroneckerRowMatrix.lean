import FiniteHilbert.KroneckerRelations
import FiniteHilbert.BoundedMemberRanks

/-! Represent the row relations by a linear map of pencils. -/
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

abbrev RowSpace (n j : ℕ) := (Fin j → Dual ℂ (Vec n)) × Dual ℂ (Vec n)

def rowTest (j : ℕ) (A : Projection n 2) : (Fin j → Vec n) →ₗ[ℂ] RowSpace n j :=
  (LinearMap.pi (fun i : Fin j ↦
    (memberLinear n (atSlope (nodes j i)) A).comp (LinearMap.proj i))).prod
      ((memberLinear n first A).comp (∑ i : Fin j, LinearMap.proj i))

theorem row_apply (j : ℕ) (A : Projection n 2) (u : Fin j → Vec n) :
    rowTest j A u =
      (fun i ↦ member (tensor A) (atSlope (nodes j i)) (u i),
        member (tensor A) first (∑ i, u i)) := by
  refine Prod.ext rfl ?_
  change member (tensor A) first ((∑ i : Fin j, LinearMap.proj i) u) = _
  rw [LinearMap.sum_apply]
  rfl

def rowMatrix (n j : ℕ) : Projection n 2 →ₗ[ℂ] (Fin j → Vec n) →ₗ[ℂ] RowSpace n j where
  toFun := rowTest j
  map_add' A B := by
    refine LinearMap.ext fun u ↦ ?_
    simp only [LinearMap.add_apply,row_apply]
    apply Prod.ext
    · exact funext fun i ↦ LinearMap.congr_fun (map_add (memberLinear n (atSlope (nodes j i))) A B) _
    exact LinearMap.congr_fun (map_add (memberLinear n first) A B) _
  map_smul' c A := by
    refine LinearMap.ext fun u ↦ ?_
    simp only [LinearMap.smul_apply,RingHom.id_apply,row_apply]
    apply Prod.ext
    · exact funext fun i ↦ LinearMap.congr_fun (map_smul (memberLinear n (atSlope (nodes j i))) c A) _
    exact LinearMap.congr_fun (map_smul (memberLinear n first) c A) _

theorem row_kernel (A : Projection n 2) (j : ℕ) :
    LinearMap.ker (rowMatrix n j A) = relations (tensor A) j := by
  ext u
  change rowTest j A u = 0 ↔ _
  rw [row_apply,mem_relations,Prod.mk_eq_zero]
  simp only [funext_iff,Pi.zero_apply]

end FiniteHilbert.Segre.Kronecker
