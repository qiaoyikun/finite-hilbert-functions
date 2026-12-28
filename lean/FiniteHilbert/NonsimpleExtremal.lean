import FiniteHilbert.NonsimpleDimension
import FiniteHilbert.FullNonmaximalDimension

/-! Distinguish the regular and singular possibilities attaining a positive nonsimple maximum. -/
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

theorem nonsimple_extremal (hx : x ∉ stratum n n)
    (hp : 0 < count K x) (he : n - 4 ≤ count K x) :
    x ∈ stratum n (n-1) ∪ extendSet n [0] (stratum (n-1) (n-1)) := by
  by_cases h : x ∈ SingularPencil.locus n
  · exact .inr (singular_extremal K h hp he)
  obtain ⟨D,hd⟩ := (Segre.regular_iff _).mp h
  have ha : (rootsOf D).card ≠ n := fun e ↦ hx ⟨D,hd,e⟩
  have := support_bound K hd
  have := (support_range hd).2
  exact .inl ⟨D,hd,by omega⟩

theorem nonmaximal_extremal (hm : ¬ IsMax x)
    (hp : 0 < count K x) (he : n - 4 ≤ count K x) :
    x ∈ stratum n (n-1) ∪ extendSet n [0] (stratum (n-1) (n-1)) :=
  nonsimple_extremal K (fun ⟨_,h,hs⟩ ↦ hm (maximal_simple h hs)) hp he

theorem off_extremal_bound (hx : x ∉ stratum n n) (hr : x ∉ stratum n (n-1))
    (hs : x ∉ extendSet n [0] (stratum (n-1) (n-1))) : count K x ≤ n - 5 := by
  by_contra! he
  exact hs ((nonsimple_extremal K hx (by omega) (by omega)).resolve_left hr)

end FiniteHilbert.Segre.Kronecker
