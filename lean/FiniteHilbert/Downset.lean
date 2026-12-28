import FiniteHilbert.SmallOrder
import Mathlib.Data.Finset.Sigma
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Restricting a diagram to the specializations of one class

Principal lower sets are order-convex, so the induced diagram has
exactly the arrows whose sources belong to the lower set.
-/

noncomputable section
namespace FiniteHilbert

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

def downCounts (x : P) : ℕ × ℕ :=
  (Nat.card (Set.Iic x), coverCount (Set.Iic x))

def downIso (f : P ≃o Q) (x : P) : Set.Iic x ≃o Set.Iic (f x) where
  toEquiv := f.toEquiv.subtypeEquiv (fun _ ↦ f.le_iff_le.symm)
  map_rel_iff' := f.le_iff_le

theorem downCounts_congr (f : P ≃o Q) (x : P) : downCounts (f x) = downCounts x :=
  Prod.ext (Nat.card_congr (downIso f x).symm.toEquiv) (coverCount_congr (downIso f x).symm)

theorem down_cover {x : P} (u v : Set.Iic x) : u.val ⋖ v.val ↔ u ⋖ v := by
  apply Set.OrdConnected.apply_covBy_apply_iff (OrderEmbedding.subtype (· ∈ Set.Iic x))
  change (Set.range (Subtype.val : Set.Iic x → P)).OrdConnected
  rw [Subtype.range_val]
  exact Set.ordConnected_Iic

def downEdges (x : P) : Edges (Set.Iic x) ≃ {e : Edges P // e.val.1 ≤ x} where
  toFun e := ⟨⟨(e.val.1.val,e.val.2.val),(down_cover _ _).mpr e.2⟩,e.val.1.property⟩
  invFun e := ⟨(⟨e.val.val.1,e.2⟩,⟨e.val.val.2,e.val.property.lt.le.trans e.2⟩),
    (down_cover _ _).mp e.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace SmallOrder

variable {n : ℕ} (D : SmallOrder n)

def indices (i : Fin n) : Finset (Fin n) := insert i (D.below i).toFinset

theorem mem_indices (j i : Fin n) : j ∈ D.indices i ↔ D.enum j ≤ D.enum i := by
  rw [indices, Finset.mem_insert, List.mem_toFinset]
  rfl

def verticesDown (i : Fin n) : Set.Iic (D.enum i) ≃ ↥(D.indices i) where
  toFun v := ⟨v.val.idx,(D.mem_indices _ _).mpr v.2⟩
  invFun j := ⟨D.enum j.val,(D.mem_indices _ _).mp j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def arrowsDown (i : Fin n) :=
  (D.indices i).sigma (fun j ↦ (D.children j).toFinset)

def edgesDown (i : Fin n) :
    {e : Edges D.Vertex // e.val.1 ≤ D.enum i} ≃ ↥(D.arrowsDown i) where
  toFun e := ⟨⟨e.val.val.1.idx,e.val.val.2.idx⟩,Finset.mem_sigma.mpr
    ⟨(D.mem_indices _ _).mpr e.2,List.mem_toFinset.mpr ((D.edge_iff _ _).mp e.val.2)⟩⟩
  invFun e := ⟨⟨(D.enum e.val.1,D.enum e.val.2),(D.edge_iff _ _).mpr
    (List.mem_toFinset.mp (Finset.mem_sigma.mp e.2).2)⟩,
    (D.mem_indices _ _).mp (Finset.mem_sigma.mp e.2).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem down_counts (i : Fin n) :
    downCounts (D.enum i) = ((D.indices i).card,(D.arrowsDown i).card) := by
  rw [downCounts,coverCount,Nat.card_congr (D.verticesDown i),
    Nat.card_congr ((downEdges _).trans (D.edgesDown i))]
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe]

end SmallOrder

end FiniteHilbert
