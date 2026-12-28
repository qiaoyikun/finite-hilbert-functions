import FiniteHilbert.KroneckerRelations

/-! Factor the row equations on a subspace through the annihilator of an orthogonal subspace. -/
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
variable {c d : ℕ} {I J : Submodule ℂ U} {a : V →ₗ[ℂ] U}

def OrthogonalTo (F : PairMap U) (a : V →ₗ[ℂ] U) (I : Submodule ℂ U) :=
  ∀ x y, y ∈ I → F (a x) y = 0

def OrthogonalTo.component (h : OrthogonalTo F a I) (l : Dual ℂ (Vec 2)) :
    V →ₗ[ℂ] I.dualAnnihilator :=
  ((member F l).comp a).codRestrict _ fun x ↦ (Submodule.mem_dualAnnihilator _).mpr
    fun y hy ↦ by rw [LinearMap.comp_apply,member_apply,h x y hy,map_zero]

def OrthogonalTo.equations (h : OrthogonalTo F a I) (j : ℕ) :
    (Fin j → V) →ₗ[ℂ] (Fin j → I.dualAnnihilator) × I.dualAnnihilator :=
  (LinearMap.pi fun i : Fin j ↦
    (h.component (atSlope (nodes j i))).comp (LinearMap.proj i)).prod
    ((h.component first).comp (∑ i : Fin j, LinearMap.proj i))

def onRow (a : V →ₗ[ℂ] U) (j : ℕ) : (Fin j → V) →ₗ[ℂ] (Fin j → U) :=
  LinearMap.pi fun i ↦ a.comp (LinearMap.proj i)

theorem OrthogonalTo.kernel (h : OrthogonalTo F a I) (v : Fin j → V) :
    v ∈ ker (h.equations j) ↔ onRow a j v ∈ relations F j := by
  have he (l : Dual ℂ (Vec 2)) (x : V) : h.component l x = 0 ↔ member F l (a x) = 0 :=
    Subtype.ext_iff
  rw [mem_ker,mem_relations]
  change ((fun i ↦ h.component (atSlope (nodes j i)) (v i)),
    h.component first ((∑ i : Fin j, LinearMap.proj i) v)) = 0 ↔
      (∀ i, member F (atSlope (nodes j i)) (a (v i)) = 0) ∧
      member F first (∑ i, a (v i)) = 0
  rw [Prod.mk_eq_zero,funext_iff,LinearMap.sum_apply,← map_sum]
  simp only [Pi.zero_apply,proj_apply,he]

end FiniteHilbert.Segre.Kronecker
