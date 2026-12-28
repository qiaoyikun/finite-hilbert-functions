import FiniteHilbert.DependentResidualBottom
import FiniteHilbert.LocallyClosedIndices

/-! Identify the independent part as a locally closed subset of the ambient class space. -/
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
variable {u : Classes [1,r,2]}
variable {v : Classes [1,r,2]}
variable {S T : Set (Classes [1,r,2])}

theorem extension_locus (n : ℕ) (L : List ℕ) (r : ℕ) :
    extendSet n L (SingularPencil.locus r)ᶜ =
      indexSet n L r ∩ (closure (dependentSet n L r))ᶜ := by
  ext x
  constructor
  · rintro ⟨u,hu,h⟩
    refine ⟨by rw [index_union]; exact .inl ⟨u,hu,h⟩,fun hx ↦ ?_⟩
    obtain ⟨y,hy⟩ := closure_nonempty_iff.mp ⟨x,hx⟩
    rw [(dependent_unique n L r).eq_singleton_of_mem hy] at hx
    exact (dependent_lt h hy).not_ge ((Moduli.specializes_iff _ _).mp
      (specializes_iff_mem_closure.mpr hx))
  rintro ⟨hx,hn⟩
  rw [index_union] at hx
  exact hx.resolve_right (fun h ↦ hn (subset_closure h))

theorem extend_locallyClosed (n : ℕ) (L : List ℕ) (r : ℕ) :
    IsLocallyClosed (extendSet n L (SingularPencil.locus r)ᶜ) := by
  rw [extension_locus]
  exact (index_locallyClosed n L r).inter isClosed_closure.isOpen_compl.isLocallyClosed

end FiniteHilbert.Segre.Kronecker
