import FiniteHilbert.MovingQuadraticInputs
import FiniteHilbert.SimultaneousKernelLift
import FiniteHilbert.MovingRowRelations
import FiniteHilbert.RecoveredSubspaceDimension

/-! Move the simultaneous orthogonal complement of all entries of row relations. -/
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

abbrev EntryTest (n p : ℕ) :=
  Σ j : Fin (p+1), (Fin j.val → Vec n) × Fin j.val × Fin 2

theorem move_perp (h : Compression.Decomposition A L H) (hp : n ≤ 2*p) :
    ∃ Q : Law (n+2) → Vec n → Vec n,
      (∀ v (l : Dual ℂ (Vec n)), PolyOn lawCoordinates (fun z ↦ l (Q z v))) ∧
      (∀ v ∈ rowPerp (tensor A) p, Q (law A) v = v) ∧
      ∀ {s} {R : Projection s 2} {Z : Projection n 2},
        Compression.Decomposition Z L R → ∀ v, Q (law Z) v ∈ rowPerp (tensor Z) p := by
  choose Q hQ h0 hq using move_relations_at h
  let F := fun (z : Law (n+2)) (i : EntryTest n p) ↦ (LinearMap.proj i.2.2.2).comp
    ((readTensor n 2 z).flip (Q i.1.val z i.2.1 i.2.2.1))
  have hf (i : EntryTest n p) (v : Vec n) : PolyOn lawCoordinates (fun z ↦ F z i v) :=
    read_tensor_poly (u := fun _ ↦ v) (v := fun z ↦ Q i.1.val z i.2.1 i.2.2.1)
      (fun _ ↦ PolyOn.const _ _)
      (fun k ↦ hQ i.1.val i.2.1 ((LinearMap.proj k : Dual ℂ (Vec n)).comp
        (LinearMap.proj i.2.2.1 : (Fin i.1.val → Vec n) →ₗ[ℂ] Vec n))) i.2.2.2
  have he {s} {R : Projection s 2} {Z : Projection n 2}
      (hz : Compression.Decomposition Z L R) (v : Vec n) (hv : v ∈ rowPerp (tensor Z) p)
      (i : EntryTest n p) : F (law Z) i v = 0 := by
    simp only [F,LinearMap.comp_apply,proj_apply,flip_apply,read_tensor]
    exact congrFun (hv _ (Nat.le_of_lt_succ i.1.isLt) _ (hq _ hz i.2.1) i.2.2.1) i.2.2.2
  have hc (v) : v ∈ rowPerp (tensor A) p ↔ ∀ i, F (law A) i v = 0 := by
    refine ⟨he h v,fun hv j hj x hx i ↦ funext fun k ↦ ?_⟩
    have := hv ⟨⟨j,Nat.lt_succ_of_le hj⟩,x,i,k⟩
    simpa only [F,LinearMap.comp_apply,proj_apply,flip_apply,read_tensor,h0 j x hx,
      Pi.zero_apply] using this
  obtain ⟨P,hP,h1,hr⟩ := move_tests F hf (law A) _ hc
  refine ⟨P,hP,h1,fun {s R Z} hz ↦ hr (law Z) _ (he hz) ?_⟩
  exact le_of_add_le_add_right ((perp_dimension h hp).trans (perp_dimension hz hp).symm).le

end FiniteHilbert.Segre.Kronecker
