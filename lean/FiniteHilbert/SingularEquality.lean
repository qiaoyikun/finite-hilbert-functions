import FiniteHilbert.SingularPencilDimension
import FiniteHilbert.SingularBlockCost

/-! Identify the unique singular list and residual type capable of a positive extremum. -/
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

theorem regular_extremal (h : u ∉ SingularPencil.locus r)
    (hp : 0 < count K u) (he : r - 3 ≤ count K u) : u ∈ stratum r r := by
  obtain ⟨D,hd⟩ := (Segre.regular_iff _).mp h
  have := support_bound K hd
  have := (support_range hd).2
  exact ⟨D,hd,by omega⟩

theorem Presents.simple (h : Presents L H x)
    (hp : 0 < count K x) (he : r - 3 ≤ count K x) :
    x ∈ extendSet n L (stratum r r) := by
  have hs : Function.Surjective H := by
    by_contra hd
    exact hp.ne' (h.zero K hd)
  obtain ⟨u,hu⟩ := h.extends_iff.mpr hs
  rw [hu.count_eq K] at hp he
  exact ⟨u,regular_extremal K hu.regular hp he,hu⟩

theorem singular_extremal (hx : x ∈ SingularPencil.locus n)
    (hp : 0 < count K x) (he : n - 4 ≤ count K x) :
    x ∈ extendSet n [0] (stratum (n-1) (n-1)) := by
  obtain ⟨L,r,H,h⟩ := presentation x
  have hn := mt cost_zero.mp (h.singular.mp hx)
  have hd := h.size
  have hb := h.bound K
  have hl := cost_one.mp (show blockSize L = 1 by omega)
  have hr : r = n-1 := by omega
  subst L r
  exact h.simple K hp (by omega)

end FiniteHilbert.Segre.Kronecker
