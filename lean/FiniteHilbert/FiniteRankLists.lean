import FiniteHilbert.NearMinimalIndices
import FiniteHilbert.ExactRankSpectrum

/-! Read the two possible lists from the ranks and the residual size. -/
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

theorem short_data (h : Presents (shortIndices z a) H x) (hx : x ∈ rankStratum n b m) :
    z = n-m ∧ a = m-b ∧ r = 3*b-2*m := by
  have hs := h.size
  rw [short_cost] at hs
  rw [h.ranks_iff,short_count,short_length] at hx
  omega

theorem second_data (h : Presents (2 :: shortIndices z a) H x) (hx : x ∈ rankStratum n b m) :
    b < m ∧ 2 ≤ 3*b-2*m ∧ z = n-m ∧ a = m-b-1 ∧ r = 3*b-2*m-2 := by
  have hs := h.size
  rw [cost_cons,short_cost] at hs
  rw [h.ranks_iff,List.count_cons,List.length_cons,short_count,short_length] at hx
  norm_num at hx
  omega

theorem finite_lists (hx : x ∈ rankStratum n b m) (ht : 3*b-2*m ≤ 3) :
    x ∈ indexSet n (shortIndices (n-m) (m-b)) (3*b-2*m) ∨
      b < m ∧ 2 ≤ 3*b-2*m ∧
        x ∈ indexSet n (2 :: shortIndices (n-m) (m-b-1)) (3*b-2*m-2) := by
  obtain ⟨L,r,H,h⟩ := presentation x
  have hs := h.size
  rw [cost_eq] at hs
  have hr := h.ranks_iff.mp hx
  obtain ⟨z,a,hp|hp⟩ := near_minimal (L := L) (by omega)
  · have hu := h.reorder hp
    obtain ⟨rfl,rfl,rfl⟩ := short_data hu hx
    exact .inl ⟨H,hu⟩
  have hu := h.reorder hp
  obtain ⟨hm,ht,rfl,rfl,rfl⟩ := second_data hu hx
  exact .inr ⟨hm,ht,H,hu⟩

end FiniteHilbert.Segre.Kronecker
