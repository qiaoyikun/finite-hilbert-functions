import FiniteHilbert.InverseImageCodimension
import FiniteHilbert.BalancedResidualCut

/-! Lift a plane of the regular residual through the recovered projection. -/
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
variable {H' : Projection r 2}
variable {P : List ℕ}

theorem lift_plane (h : Compression.Decomposition Z M R)
    {b : Vec m →ₗ[ℂ] Vec s} (hb : Function.Injective b) :
    ∃ (p : ℕ) (a : Vec p →ₗ[ℂ] Vec n), p + M.sum + s = n + m ∧
      Function.Injective a ∧ Cut (pull R b LinearMap.id) (pull Z a LinearMap.id) := by
  obtain ⟨q,u,hu,hq,he⟩ := recover_half h
  let I := recoveredSpace Z
  let f := q.domRestrict I
  have hf : Function.Surjective f := fun x ↦ ⟨⟨u x,hu x⟩,hq x⟩
  let T := (LinearMap.range b).comap f
  let p := finrank ℂ T
  letI := Module.Free.of_divisionRing ℂ T
  let e := LinearEquiv.ofFinrankEq (Vec p) T (R := ℂ) (by simp [Vec,p])
  let g := T.subtype.comp e.toLinearMap
  let a := I.subtype.comp g
  refine ⟨p,a,?_,I.subtype_injective.comp (T.subtype_injective.comp e.injective),?_⟩
  · have hd := comap_exact hf (LinearMap.range b)
    rw [finrank_range_of_inj hb] at hd
    have hi : finrank ℂ I + M.sum = n := perp_dimension h (by omega)
    change finrank ℂ I + _ = p + _ at hd
    simp only [Vec,finrank_pi,Fintype.card_fin] at hd
    rw [Nat.add_right_comm,← hd,Nat.add_right_comm,hi]
  obtain ⟨c,hc⟩ := b.exists_leftInverse_of_injective (ker_eq_bot.mpr hb)
  let d := c.comp (q.comp a)
  have hd (x) : b (d x) = q (a x) := by
    have hm : q (a x) ∈ LinearMap.range b := (e x).property
    obtain ⟨y,hy⟩ := hm
    change b (c (q (a x))) = _
    rw [← hy,show c (b y) = y from LinearMap.congr_fun hc y]
  have ht : pull Z a LinearMap.id = pull (pull R b LinearMap.id) d LinearMap.id := by
    apply SymSq.hom_ext
    intro x y
    rw [← tensor_apply,← tensor_apply,tensor_pull,tensor_pull,tensor_pull,
      LinearMap.id_apply,LinearMap.id_apply,LinearMap.id_apply,hd,hd]
    exact he _ (g x).property _ (g y).property
  rw [ht]
  exact Cut.of_pull _ d

end FiniteHilbert.Segre.Kronecker
