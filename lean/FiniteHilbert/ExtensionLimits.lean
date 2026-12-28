import FiniteHilbert.ExtendedFamily
import FiniteHilbert.KroneckerLawFamily
import FiniteHilbert.QuadraticClassClosure

/-! Carry closures of arbitrary regular families through a fixed list of singular blocks. -/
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

theorem extends_of_decomposition (ha : Decomposition A L H) (hu : law H ∈ orbit u) :
    ∃ x, Extends L u x ∧ law A ∈ orbit x := by
  obtain ⟨x,hx⟩ := residual_class.mpr ((list_onto ha).mpr (.inr (surj_of_orbit hu)))
  exact ⟨x,⟨H,hu,A,hx,ha⟩,hx⟩

theorem Presents.in_orbit (h : Presents L H x) (ha : Decomposition A L H) :
    law A ∈ orbit x := by
  obtain ⟨y,hy⟩ := residual_class.mpr ((list_onto ha).mpr h.output)
  have g : Presents L H y := ⟨A,hy,ha⟩
  rwa [h.eq g (.refl _) (.refl _)]

theorem Presents.limit (h : Presents L H x) (hs : S ⊆ (SingularPencil.locus r)ᶜ)
    (hu : law H ∈ lawClosure (coordinateLaws S)) : x ∈ closure (extendSet n L S) := by
  obtain ⟨f,hf,he⟩ := list_family h.size
  have hm : Set.MapsTo f (coordinateLaws S) (coordinateLaws (extendSet n L S)) := by
    rintro _ ⟨v,hv,R,hr,rfl⟩
    obtain ⟨B,hb,eq⟩ := he R (mt (SingularPencil.in_locus hr).mpr (hs hv))
    obtain ⟨y,hy,hy'⟩ := extends_of_decomposition hb hr
    exact ⟨y,⟨v,hv,hy⟩,B,hy',eq.symm⟩
  obtain ⟨A,ha,eq⟩ := he H h.regular
  rw [coordinate_closure _ (h.in_orbit ha),← eq]
  exact map_closure f hf hm hu

theorem extension_limit (h : Extends L u x) (hs : S ⊆ (SingularPencil.locus r)ᶜ)
    (hu : u ∈ closure S) : x ∈ closure (extendSet n L S) := by
  obtain ⟨H,hH,h⟩ := h
  exact h.limit hs ((coordinate_closure _ hH).mp hu)

end FiniteHilbert.Segre.Kronecker
