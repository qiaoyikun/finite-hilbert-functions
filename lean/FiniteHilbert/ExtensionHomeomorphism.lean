import FiniteHilbert.TopologicalCancellation

/-! Upgrade the extension bijection on any regular family to a homeomorphism. -/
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

theorem extension_image {e : S ≃ extendSet n L S} (he : ∀ u, Extends L u.val (e u).val)
    (T : Set S) : Subtype.val '' (e '' T) = extendSet n L (Subtype.val '' T) := by
  ext y
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨_,⟨u,hu,rfl⟩,he u⟩
  rintro ⟨_,⟨u,hu,rfl⟩,hy⟩
  exact ⟨e u,⟨u,hu,rfl⟩,((he u).eq_iff hy).mpr ⟨.refl _,rfl⟩⟩

theorem extend_homeomorph (hd : n = r + blockSize L) (hs : S ⊆ (SingularPencil.locus r)ᶜ) :
    ∃ e : S ≃ₜ extendSet n L S, ∀ u, Extends L u.val (e u).val := by
  obtain ⟨e,he⟩ := extend_equiv hd hs
  have hc (T : Set S) (u : S) : e u ∈ closure (e '' T) ↔ u ∈ closure T := by
    rw [closure_subtype,closure_subtype,extension_image he]
    exact (he u).closure_iff
  refine ⟨⟨e,?_,?_⟩,he⟩
  · refine continuous_iff_isClosed.mpr fun T ht ↦ isClosed_of_closure_subset ?_
    intro u hu
    exact closure_minimal (Set.image_preimage_subset e T) ht ((hc _ u).mpr hu)
  refine continuous_iff_isClosed.mpr fun T ht ↦ isClosed_of_closure_subset ?_
  intro y hy
  have he' : e.symm ⁻¹' T = e '' T := by ext; simp
  change y ∈ closure (e.symm ⁻¹' T) at hy
  rw [he'] at hy
  exact ht.closure_subset ((hc T (e.symm y)).mp (by rwa [e.apply_symm_apply]))

end FiniteHilbert.Segre.Kronecker
