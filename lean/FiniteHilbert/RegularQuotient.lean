import FiniteHilbert.RegularCandidates

/-! The quotient by two-way comparison is the order of regular specializations. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}
variable {D : Lists n}

def Nodes (D : Lists n) := Quotient (Setoid.ker (point D))

def node (p : Candidate D) : Nodes D := Quotient.mk _ p

def nodesEquiv (D : Lists n) : Nodes D ≃ regularBelow D.point :=
  Setoid.quotientKerEquivOfSurjective _ (point_onto D)

instance (D : Lists n) : Finite (Nodes D) :=
  Finite.of_surjective (node (D := D)) (fun u ↦ Quotient.exists_rep u)

instance (D : Lists n) : PartialOrder (Nodes D) :=
  PartialOrder.lift (nodesEquiv D) (nodesEquiv D).injective

def nodesIso (D : Lists n) : Nodes D ≃o regularBelow D.point where
  toEquiv := nodesEquiv D
  map_rel_iff' := Iff.rfl

theorem nodes_spec (p : Candidate D) : (nodesIso D (node p)).val = (point D p).val :=
  rfl

theorem nodes_card (D : Lists n) :
    Nat.card (Nodes D) = (regularBelow D.point).ncard :=
  Nat.card_congr (nodesEquiv D)

theorem node_eq (p q : Candidate D) :
    node p = node q ↔ Compare n (recordOf p.val) (recordOf q.val) ∧
      Compare n (recordOf q.val) (recordOf p.val) := by
  rw [compare_eq (point_rep p) (point_rep q)]
  exact Quotient.eq.trans Subtype.ext_iff

theorem node_le (p q : Candidate D) :
    node q ≤ node p ↔ Compare n (recordOf p.val) (recordOf q.val) :=
  (compare_iff (point_rep p) (point_rep q)).symm

end FiniteHilbert.Segre.Collision
