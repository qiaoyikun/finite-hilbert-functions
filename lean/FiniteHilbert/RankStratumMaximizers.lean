import FiniteHilbert.FiniteRankLists
import FiniteHilbert.SingularEquality

/-! Characterize positive extremal points of each joint rank stratum. -/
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
variable {b a z : ℕ}

theorem minimal_list (hx : x ∈ rankStratum n b m) (h : Presents L H x)
    (he : 3*b-2*m ≤ r) : L.Perm (shortIndices (n-m) (m-b)) := by
  have hs := h.size
  rw [cost_eq] at hs
  have hr := h.ranks_iff.mp hx
  obtain ⟨z,a,hp|hp⟩ := near_minimal (L := L) (by omega)
  · obtain ⟨rfl,rfl,_⟩ := short_data (h.reorder hp) hx
    exact hp
  obtain ⟨_,_,_,_,hd⟩ := second_data (h.reorder hp) hx
  omega

theorem rank_stratum_max (hx : x ∈ rankStratum n b m) (hp : 0 < count K x)
    (he : 3*b-2*m-3 ≤ count K x) :
    x ∈ extendSet n (shortIndices (n-m) (m-b)) (stratum (3*b-2*m) (3*b-2*m)) := by
  obtain ⟨L,r,H,h⟩ := presentation x
  obtain ⟨hr,ha⟩ := hx
  have := h.bound K
  have := h.active_bound
  have hd : r = 3*b-2*m := by omega
  have hu := h.reorder (minimal_list ⟨hr,ha⟩ h hd.ge)
  subst r
  exact hu.simple K hp he

end FiniteHilbert.Segre.Kronecker
