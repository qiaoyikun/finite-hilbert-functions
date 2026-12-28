import FiniteHilbert.ResidualCancellation
import FiniteHilbert.RecoverRegularResidual

/-! Cancel all singular blocks using only the bounded relation spaces. -/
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

theorem active_residual (h : Compression.Decomposition A L H) :
    Function.Injective (tensor H) :=
  by_contra fun hn ↦ h.regular (SingularPencil.singular_of_inactive hn)

theorem residual_eq (h : Compression.Decomposition A L H)
    (g : Compression.Decomposition B M R) (he : Congruent (tensor A) (tensor B)) :
    Congruent (tensor H) (tensor R) := by
  have ha := recover (p := n+m) h (by omega)
  have hb := recover (p := n+m) g (by omega)
  exact ha.unique (hb.transport he) (active_residual h) (active_residual g)

theorem residual_dimension (h : Compression.Decomposition A L H)
    (g : Compression.Decomposition B M R) (he : Congruent (tensor A) (tensor B)) :
    r = s := by
  obtain ⟨e,_⟩ := residual_eq h g he
  simpa only [Vec,finrank_pi,Fintype.card_fin] using e.finrank_eq

end FiniteHilbert.Segre.Kronecker
