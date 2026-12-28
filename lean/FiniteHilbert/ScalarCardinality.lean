import FiniteHilbert.ScalarAutomorphisms
import FiniteHilbert.BinaryOrderIsos

/-!
# Exact size of the isomorphism space of long scalar diagrams

The simple cubic cell alone can support as many permutations as the
whole diagram. The count also applies to isomorphisms across tails.
-/
noncomputable section
open HilbertModality
namespace FiniteHilbert.LongScalar.Exact
open scoped Classical
open BinaryForms hiding bottom
open BinaryForms.Marked Projection
open Parameters Descent

variable {n e f r i j l : ℕ} {k K : Subfield ℂ} {J : Finset ℕ} {js : List ℕ}
variable (he : n+2 < e) (hf : n+2 < f) {x y : vertices k n e}
variable {p : Equiv.Perm ℕ}
open Presentation
variable {I : Finset ℕ}

open Cardinal

theorem cubic_cell (hn : 3 ≤ n) (k : Subfield ℂ) :
    Nonempty (↥(cell he k {1,3}) ≃ k) := by
  have hv := pair_labels (show Valid n 1 from ⟨by decide,by omega⟩) (show Valid n 3 from
    ⟨by decide,hn⟩)
  have hl : 3 ≤ best [3,1] := (pair_count (by decide) (by decide) (by decide)).mpr
    ⟨3,le_rfl,rfl⟩
  simpa [Finset.pair_comm] using cell_large he k hv hl

def extendOne (hn : 3 ≤ n) (k : Subfield ℂ) (J : Finset ℕ) :
    Equiv.Perm ↥(cell he k J) ↪ (vertices k n e ≃o vertices k n e) where
  toFun m := (independent he he (ne_of_gt hn) k k).symm (Pi.mulSingle J m)
  inj' := (independent he he (ne_of_gt hn) k k).symm.injective.comp (Pi.mulSingle_injective J)

include he in
theorem cardinal_self (hn : 3 ≤ n) (k : Subfield ℂ) :
    #(vertices k n e ≃o vertices k n e) = 2 ^ Cardinal.lift.{1} #k := by
  obtain ⟨q⟩ := Projection.diagram_card he k hn
  haveI : Infinite ↥(vertices k n e) := q.infinite_iff.mpr inferInstance
  have hc := mk_congr_lift q
  rw [Cardinal.lift_id'] at hc
  rw [← hc,← mk_perm_eq_two_power]
  obtain ⟨j⟩ := cubic_cell he hn k
  refine le_antisymm (mk_le_of_injective
    (f := fun u : vertices k n e ≃o vertices k n e ↦ u.toEquiv) RelIso.toEquiv_injective) ?_
  exact mk_le_of_injective
    ((extendOne he hn k {1,3}).injective.comp (q.trans j.symm).permCongr.injective)

include he in
theorem cardinal_between (hn : 3 ≤ n) (q : vertices k n e ≃o vertices K n f) :
    #(vertices k n e ≃o vertices K n f) = 2 ^ Cardinal.lift.{1} #k := by
  rw [← mk_congr (BinaryForms.Common.composeRight q),cardinal_self he hn]

def complexIsos (he : n+2 < e) (hf : n+2 < f) :
    (Space n e ≃o Space n f) ≃ (vertices ⊤ n e ≃o vertices ⊤ n f) := by
  rw [Common.top_vertices he,Common.top_vertices hf]
  exact (BinaryForms.Common.onFull _ _).symm

include he hf in
theorem full_cardinality :
    #(Space n e ≃o Space n f) =
      if n ≤ 1 then 1 else if n = 2 then 2 else 2 ^ Cardinal.lift.{1} #ℂ := by
  rw [mk_congr (complexIsos he hf)]
  split
  next hn => simpa using mk_congr_lift (oneIso he hf hn ⊤ ⊤)
  split
  next hn =>
    subst n
    simpa using mk_congr_lift (twoIsos he hf ⊤ ⊤)
  obtain ⟨q⟩ := (Projection.classification he hf ⊤ ⊤).mpr ⟨rfl,.inr ⟨Equiv.refl _⟩⟩
  have ht : #(↥(⊤ : Subfield ℂ)) = #ℂ := mk_congr (Equiv.Set.univ _)
  rw [cardinal_between he (by omega) q,ht]

end FiniteHilbert.LongScalar.Exact
