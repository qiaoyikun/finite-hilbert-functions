import FiniteHilbert.QuadraticTableDomain
import FiniteHilbert.KroneckerLawFamily
import FiniteHilbert.ExtendedFamily
import FiniteHilbert.SegreTypeUnions

/-! Take the constructible graph of adjoining a fixed list of singular blocks. -/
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
open Determinants

theorem extension_graph (hd : n = r + blockSize L) :
    Moduli.ConstructibleRel (Extends (r := r) (n := n) L) := by
  obtain ⟨f,hf,he⟩ := list_family hd
  have ht := table_domain (regular_constructible r)
  apply relation_of_family (ρ := Extends (r := r) (n := n) L)
    (@Quad.law r 2) (f ∘ Quad.law) ht (Quad.law_poly r 2)
    (table_poly (f := f) hf)
  · rintro c ⟨u,hu,hc⟩
    obtain ⟨H,rfl⟩ := entries_onto r 2 c
    change law H ∈ orbit u at hc
    have hr := mt (SingularPencil.in_locus hc).mpr hu
    obtain ⟨A,hA,eq⟩ := he H hr
    have hs := (list_onto hA).mpr (.inr (surj_of_orbit hc))
    obtain ⟨x,hx⟩ := residual_class.mpr hs
    refine ⟨u,x,hc,?_,H,hc,A,hx,hA⟩
    change f (law H) ∈ orbit x
    rwa [eq]
  rintro u x ⟨H,hu,h⟩
  obtain ⟨A,hA,eq⟩ := he H h.regular
  refine ⟨entries H,⟨u,mt (SingularPencil.in_locus hu).mp h.regular,hu⟩,hu,?_⟩
  change f (law H) ∈ orbit x
  rw [eq]
  obtain ⟨y,hy⟩ := residual_class.mpr ((list_onto hA).mpr (.inr (surj_of_orbit hu)))
  have hy' : Presents L H y := ⟨A,hy,hA⟩
  rwa [h.eq hy' (.refl _) (.refl _)]

theorem extend_constructible (hd : n = r + blockSize L) (hs : Moduli.Constructible S) :
    Moduli.Constructible (extendSet n L S) := (extension_graph hd).flip.preimage hs

end FiniteHilbert.Segre.Kronecker
