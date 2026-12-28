import FiniteHilbert.KroneckerClassCriterion
import FiniteHilbert.ConjugateProjection

/-! Twist the symmetric tensor and detect singularity without an independence assumption. -/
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

theorem twist_tensor {q : ℕ} (A : Projection n q) (u v : Vec n) :
    tensor (twistProjection σ A) (twist σ _ u) (twist σ _ v) =
      twist σ _ (tensor A u v) := by
  rw [tensor_apply,← twist_mul,twistProjection_apply,tensor_apply]

theorem twist_surjective {q : ℕ} (A : Projection n q) :
    Function.Surjective (twistProjection σ A) ↔ Function.Surjective A := by
  constructor
  · intro h v
    obtain ⟨u,hu⟩ := h (twist σ _ v)
    obtain ⟨z,rfl⟩ := (twist σ _).surjective u
    rw [twistProjection_apply] at hu
    exact ⟨z,(twist σ _).injective hu⟩
  intro h v
  obtain ⟨b,rfl⟩ := (twist σ _).surjective v
  obtain ⟨a,rfl⟩ := h b
  exact ⟨twist σ _ a,twistProjection_apply σ A a⟩

theorem twist_singular (A : Projection n 2) :
    SingularPencil.Singular (twistProjection σ A) ↔ SingularPencil.Singular A := by
  constructor
  · intro h a b hn
    obtain ⟨u,hu,he⟩ := h (σ a) (σ b) (by simpa using hn)
    obtain ⟨v,rfl⟩ := (twist σ _).surjective u
    refine ⟨v,(map_ne_zero_iff _ (twist σ _).injective).mp hu,LinearMap.ext fun y ↦ ?_⟩
    have hh := DFunLike.congr_fun he (twist σ _ y)
    change σ a * tensor (twistProjection σ A) _ _ 0 +
      σ b * tensor (twistProjection σ A) _ _ 1 = 0 at hh
    rw [twist_tensor,twist_apply,twist_apply,← map_mul,← map_mul,← map_add,map_eq_zero_iff _ σ.injective] at hh
    exact hh
  intro h a b hn
  obtain ⟨a,rfl⟩ := σ.surjective a
  obtain ⟨b,rfl⟩ := σ.surjective b
  obtain ⟨v,hv,he⟩ := h a b (by simpa using hn)
  refine ⟨twist σ _ v,(map_ne_zero_iff _ (twist σ _).injective).mpr hv,LinearMap.ext fun y ↦ ?_⟩
  obtain ⟨y,rfl⟩ := (twist σ _).surjective y
  change σ a * tensor (twistProjection σ A) _ _ 0 +
    σ b * tensor (twistProjection σ A) _ _ 1 = 0
  rw [twist_tensor,twist_apply,twist_apply,← map_mul,← map_mul,← map_add,map_eq_zero_iff _ σ.injective]
  exact DFunLike.congr_fun he y

end FiniteHilbert.Segre.Kronecker
