import FiniteHilbert.RegularHasseRule
import FiniteHilbert.RegularQuotient
import FiniteHilbert.OrderCounts

/-! Finite directed paths and genuine covers in the full class order. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}
variable {D : Lists n}

theorem below_cover {a b : regularBelow x} :
    b ⋖ a ↔ b.val ⋖ a.val := by
  constructor
  · intro h
    refine ⟨h.lt,fun {z} hb ha ↦ ?_⟩
    have hz : z ∈ regularBelow x := ⟨ha.le.trans a.property.1,
      fun k ↦ b.property.2 (SingularPencil.lower n hb.le k)⟩
    exact h.2 (c := ⟨z,hz⟩) hb ha
  intro h
  exact ⟨h.lt,fun {_} hb ha ↦ h.2 hb ha⟩

theorem node_cover (p q : Candidate D) :
    node q ⋖ node p ↔ (point D q).val ⋖ (point D p).val :=
  (nodesIso D).map_covBy.symm.trans below_cover

theorem node_edge (p q : Candidate D) (hr : Ranked rows) (hs : Ranked other)
    (he : (recordOf p.val).Perm rows.flatten) (hk : (recordOf q.val).Perm other.flatten) :
    Arrow (node p) (node q) ↔ RegularEdge rows other :=
  (node_cover p q).trans (hr.cover_iff hs (perm_rep (point_rep p) he) (perm_rep (point_rep q) hk))

theorem nodes_reach (p q : Candidate D) :
    Relation.ReflTransGen Arrow (node p) (node q) ↔
      Compare n (recordOf p.val) (recordOf q.val) :=
  (reach_iff _ _).trans (node_le p q)

theorem nodes_counts (D : Lists n) :
    Nat.card (Nodes D) = (regularBelow D.point).ncard ∧
    coverCount (Nodes D) = coverCount (regularBelow D.point) :=
  ⟨nodes_card D,coverCount_congr (nodesIso D)⟩

end FiniteHilbert.Segre.Collision
