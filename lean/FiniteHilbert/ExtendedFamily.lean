import FiniteHilbert.KroneckerExtension

/-! Transfer a whole regular family, including all parameter counts. -/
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
variable {u : Classes [1,r,2]} (K : Subfield ℂ)
variable {v : Classes [1,r,2]}
variable {S T : Set (Classes [1,r,2])}

def extendSet (n : ℕ) (L : List ℕ) (S : Set (Classes [1,r,2])) :=
  {x : Classes [1,n,2] | ∃ u ∈ S, Extends L u x}

theorem extend_equiv (hd : n = r + blockSize L) (hs : S ⊆ (SingularPencil.locus r)ᶜ) :
    ∃ e : S ≃ extendSet n L S, ∀ u, Extends L u.val (e u).val := by
  choose f hf using fun u : S ↦ extends_iff.mpr ⟨hd,hs u.property⟩
  let g : S → extendSet n L S := fun u ↦ ⟨f u,u,u.property,hf u⟩
  have hi : Function.Injective g := by
    intro a b hab
    exact Subtype.ext (((hf a).eq_iff (hf b)).mp (congrArg Subtype.val hab)).2
  have ho : Function.Surjective g := by
    rintro ⟨x,u,hu,hx⟩
    exact ⟨⟨u,hu⟩,Subtype.ext (((hf ⟨u,hu⟩).eq_iff hx).mpr ⟨.refl _,rfl⟩)⟩
  exact ⟨Equiv.ofBijective g ⟨hi,ho⟩,hf⟩

theorem extend_spectrum (hd : n = r + blockSize L) (hs : S ⊆ (SingularPencil.locus r)ᶜ)
    (j : ℕ) : (∃ x ∈ extendSet n L S, count K x = j) ↔ ∃ u ∈ S, count K u = j := by
  constructor
  · rintro ⟨x,⟨u,hu,hx⟩,hj⟩
    exact ⟨u,hu,(hx.count_eq K).symm.trans hj⟩
  rintro ⟨u,hu,hj⟩
  obtain ⟨x,hx⟩ := extends_iff.mpr ⟨hd,hs hu⟩
  exact ⟨x,⟨u,hu,hx⟩,(hx.count_eq K).trans hj⟩

end FiniteHilbert.Segre.Kronecker
