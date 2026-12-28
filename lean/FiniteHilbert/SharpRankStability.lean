import FiniteHilbert.ExactRankSpectrum
import FiniteHilbert.ClosedAdjoin
import FiniteHilbert.StableRankIdeal

/-! Give the precise stabilization threshold and the homeomorphism of rank ideals. -/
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

theorem missed_rank (hn : 0 < n) (hm : n < m) (hb : 2 ≤ b) (hl : n < 3*b/2) :
    ∃ x ∈ rankIdeal m b, activeDim x = n+1 ∧ x ∉ Set.range (rankEmbedding hn hm.le b) := by
  have hf : Fits m (min b (n+1)) (n+1) := by unfold Fits; omega
  obtain ⟨x,hr,ha⟩ := rank_nonempty.mpr hf
  refine ⟨x,hr.le.trans (min_le_left _ _),ha,?_⟩
  rintro ⟨u,rfl⟩
  rw [show rankEmbedding hn hm.le b u = adjoin hn (by decide) hm.le u.val from rfl,
    (adjoin_spec hn (by decide) hm.le u.val).2] at ha
  have := active_le u.val
  omega

theorem rank_range_iff (hn : 0 < n) (hm : n < m) (hb : 2 ≤ b) :
    Set.range (rankEmbedding hn hm.le b) = rankIdeal m b ↔ 3*b/2 ≤ n := by
  refine ⟨fun he ↦ ?_,rank_range hn hm.le⟩
  by_contra! hl
  obtain ⟨x,hx,_,hu⟩ := missed_rank hn hm hb hl
  exact hu (he.symm ▸ hx)

theorem rank_embedding (hn : 0 < n) (hm : n ≤ m) (hb : 3*b/2 ≤ n) :
    Topology.IsEmbedding (rankIso hn hm hb) :=
  ((adjoin_embedding hn (by decide : 0 < 2) hm).isEmbedding.comp
    (Topology.IsEmbedding.subtypeVal (p := fun x ↦ x ∈ rankIdeal n b))).codRestrict
      (rankIdeal m b) (fun x ↦ (rankIso hn hm hb x).property)

def rankHomeomorph (hn : 0 < n) (hm : n ≤ m) (hb : 3*b/2 ≤ n) :
    rankIdeal n b ≃ₜ rankIdeal m b :=
  (rankIso hn hm hb).toEquiv.toHomeomorphOfIsInducing (rank_embedding hn hm hb).isInducing

theorem rankHomeomorph_apply (hn : 0 < n) (hm : n ≤ m) (hb : 3*b/2 ≤ n)
    (x : rankIdeal n b) : rankHomeomorph hn hm hb x = rankIso hn hm hb x := rfl

end FiniteHilbert.Segre.Kronecker
