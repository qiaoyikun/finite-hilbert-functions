import FiniteHilbert.ConjugateKroneckerBlock

/-! Descend the conjugated splitting to the algebra isomorphism classes. -/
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
open Parameters
attribute [local instance] RingHomInvPair.of_ringEquiv
variable (σ : ℂ ≃+* ℂ)

theorem twist_split (h : SplitBlock A k H) :
    SplitBlock (twistProjection σ A) k (twistProjection σ H) := by
  obtain ⟨e,he⟩ := split_iff.mp h
  let g := twistProduct σ (twistBlock σ k) (twist σ (Fin r))
  let f : Vec n ≃ₗ[ℂ] ChainSpace k × Vec r :=
    (twist σ (Fin n)).symm.trans (e.trans g)
  have hf (u) : f (twist σ (Fin n) u) = g (e u) := by
    simp only [f,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  apply split_iff.mpr
  refine ⟨f,fun x y ↦ ?_⟩
  obtain ⟨u,rfl⟩ := (twist σ _).surjective x
  obtain ⟨v,rfl⟩ := (twist σ _).surjective y
  rw [twist_tensor,he,hf,hf,orth_apply,orth_apply,map_add,twist_block,← twist_tensor]
  rfl

theorem twist_decomposition (h : Compression.Decomposition A L H) :
    Compression.Decomposition (twistProjection σ A) L (twistProjection σ H) := by
  induction h with
  | done hr => exact .done (mt (twist_singular σ _).mp hr)
  | step hk _ ih => exact .step (twist_split σ hk) ih

theorem Presents.twist (h : Presents L H x) :
    Presents L (twistProjection σ H) (twistOrder σ _ x) := by
  obtain ⟨A,ha,h⟩ := h
  exact ⟨_,twistProjection_mem σ ha,twist_decomposition σ h⟩

theorem Presents.stabilizer (h : Presents L H x) :
    twistOrder σ _ x = x ↔ Equivalent (tensor (twistProjection σ H)) (tensor H) := by
  rw [(h.twist σ).eq_iff h,and_iff_right (.refl L)]

end FiniteHilbert.Segre.Kronecker
