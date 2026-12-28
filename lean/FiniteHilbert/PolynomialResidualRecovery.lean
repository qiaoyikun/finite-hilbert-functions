import FiniteHilbert.MovingResidualSection

/-! Extract the residual up to a linear restriction by one polynomial map on laws. -/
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

theorem recover_family (h : Compression.Decomposition A L H) :
    ∃ f : Law (n+2) → Law (r+2),
      (∀ i, PolyOn lawCoordinates (fun z ↦ lawCoordinates (f z) i)) ∧
      f (law A) = law H ∧
      ∀ {s} {R : Projection s 2} {Z : Projection n 2}, Compression.Decomposition Z L R →
        ∃ g : Vec r →ₗ[ℂ] Vec s, f (law Z) = law (pull R g LinearMap.id) := by
  obtain ⟨q,s,hs,hq,he⟩ := recover_half h
  obtain ⟨g,hg,h0,hw⟩ := move_section h (by omega) s hs
  refine ⟨fun z ↦ restrictLaw (g z) LinearMap.id z,moving_restriction hg _,?_,
    fun {a R Z} hz ↦ ?_⟩
  · simp only [h0,restrict_eq]
    refine congrArg law (SymSq.hom_ext fun v w ↦ ?_)
    rw [← tensor_apply,← tensor_apply,tensor_pull,LinearMap.id_apply,
      he _ (hs v) _ (hs w),hq,hq]
  obtain ⟨p,_,_,_,hp⟩ := recover_half hz
  refine ⟨p.comp (g (law Z)),?_⟩
  simp only [restrict_eq]
  refine congrArg law (SymSq.hom_ext fun v w ↦ ?_)
  rw [← tensor_apply,← tensor_apply,tensor_pull,tensor_pull,
    hp _ (hw hz v) _ (hw hz w)]
  rfl

end FiniteHilbert.Segre.Kronecker
