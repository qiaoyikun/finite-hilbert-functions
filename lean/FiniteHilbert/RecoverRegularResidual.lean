import FiniteHilbert.RecoverFromRelations
import FiniteHilbert.KroneckerBlockOrthogonal

/-! Recover the residual pair on the common orthogonal complement at half-size depth. -/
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

theorem recover (h : Compression.Decomposition A L H) (hp : n ≤ 2*p) :
    Recovers (tensor A) (tensor H) p := by
  induction h with
  | done hr =>
    refine ⟨LinearMap.id,LinearMap.id,fun _ ↦ ?_,fun _ ↦ rfl,fun _ _ _ _ ↦ rfl⟩
    rw [regular_perp hr]
    exact Submodule.mem_top
  | @step n m r k A B H L hk _ ih =>
    have := hk.dim
    have hr := ih (by omega)
    exact (hr.adjoin (F := block k) (fun _ hx _ hy ↦
      perp_isotropic (by omega) hx hy)).transport (split_iff.mp hk)

theorem recover_half (h : Compression.Decomposition A L H) :
    Recovers (tensor A) (tensor H) ((n+1)/2) := recover h (by omega)

end FiniteHilbert.Segre.Kronecker
