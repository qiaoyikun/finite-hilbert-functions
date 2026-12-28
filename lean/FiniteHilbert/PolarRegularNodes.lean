import FiniteHilbert.RegularNodeEdges

/-! One finite enumeration for both choices of the terminal space. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}
variable {D : Lists n}
open SymSq
variable {q : ℕ} {x' : Classes [1,n,q]}

def polarBelow (x' : Classes [1,n,q]) :=
  {y' : Classes [1,n,q] | y' ≤ x' ∧
    ∃ y : Classes [1,n,2], DualPair y y' ∧ y ∉ SingularPencil.locus n}

theorem below_iff {y' : Classes [1,n,q]} (hx : DualPair x x') (hy : DualPair y y') :
    y ∈ regularBelow x ↔ y' ∈ polarBelow x' := by
  refine ⟨fun h ↦ ⟨(Fixed.polar_le_iff hx hy).mpr h.1,y,hy,h.2⟩,?_⟩
  rintro ⟨h,z,hz,hr⟩
  exact ⟨(Fixed.polar_le_iff hx hy).mp h,(hz.symm.unique hy.symm) ▸ hr⟩

def polarIso (hx : DualPair x x') : regularBelow x ≃o polarBelow x' := by
  have h : 0 < n ∧ 0 < q := by simpa [wellFormed] using (rep x').property.1
  let e := dualOrderIso h.1 (by decide : 0 < 2) h.2 hx.sum
  have he : ∀ y, DualPair y (e y) := SymSq.dual_spec h.1 h.2 hx.sum
  exact ⟨e.toEquiv.subtypeEquiv (fun y ↦ below_iff hx (he y)),fun {_ _} ↦ e.le_iff_le⟩

theorem polarIso_spec (hx : DualPair x x') (y : regularBelow x) :
    DualPair y.val (polarIso hx y).val := by
  have h : 0 < n ∧ 0 < q := by simpa [wellFormed] using (rep x').property.1
  exact SymSq.dual_spec h.1 h.2 hx.sum y.val

def polarNodes (hx : DualPair D.point x') := (nodesIso D).trans (polarIso hx)

theorem polar_nodes_counts (hx : DualPair D.point x') :
    (polarBelow x').Finite ∧ Nat.card (Nodes D) = (polarBelow x').ncard ∧
    coverCount (Nodes D) = coverCount (polarBelow x') := by
  let e := polarNodes hx
  exact ⟨Set.finite_coe_iff.mp (Finite.of_equiv _ e.toEquiv),
    Nat.card_congr e.toEquiv,coverCount_congr e⟩

theorem polar_node_cover (hx : DualPair D.point x') (p r : Candidate D) :
    node r ⋖ node p ↔
      (polarNodes hx (node r)).val ⋖ (polarNodes hx (node p)).val :=
  (node_cover p r).trans
    (polar_cover (polarIso_spec hx (nodesIso D (node p)))
      (polarIso_spec hx (nodesIso D (node r)))).symm

end FiniteHilbert.Segre.Collision
