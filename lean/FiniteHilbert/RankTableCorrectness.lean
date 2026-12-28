import FiniteHilbert.TransportListing
import FiniteHilbert.DirectedCovers
import FiniteHilbert.LocallyClosedArrows

/-! Transfer counts, names, paths and all ambient edges to the actual printed table. -/
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Calculator Collision
variable {A : Type*} {B : Type*} [PartialOrder A] [PartialOrder B] {g : Table}
variable {S : Set A}

def TableCorrect (S : Set A) (g : Table) : Prop :=
  (keys g).Nodup ∧ (pairs g).Nodup ∧ sizes g = (S.ncard,inside S) ∧
  ∃ f : S → Key, Function.Injective f ∧
    (∀ k, k ∈ keys g ↔ ∃ a, f a = k) ∧
    (∀ u v, edge g u v ↔ ∃ a b : S, Arrow a.val b.val ∧ f a = u ∧ f b = v) ∧
    ∀ a b : S, Calculator.path g (f a) (f b) ↔ b.val ≤ a.val

theorem Listed.correct (h : Listed (↥S) g)
    (hc : ∀ x y : S, Arrow x.val y.val ↔ Arrow x y) : TableCorrect S g := by
  obtain ⟨D⟩ := h
  let f : S → Key := D.rows.name ∘ D.iso.symm
  rw [← D.table]
  refine ⟨D.rows.keys_distinct,D.rows.pairs_distinct,?_,f,
    D.rows.unique.comp D.iso.symm.injective,?_,?_,?_⟩
  · have he := count_inside (Subtype.val : S → A) Subtype.val_injective hc
    rw [Subtype.range_val] at he
    change inside S = coverCount S at he
    rw [D.rows.sizes_table,coverCount_congr D.iso,Nat.card_congr D.iso.toEquiv,
      Set.Nat.card_coe_set_eq,he]
  · intro k
    rw [D.rows.mem_keys]
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨D.iso a,by simp [f]⟩
    exact fun ⟨a,ha⟩ ↦ ⟨D.iso.symm a,ha⟩
  · intro u v
    rw [D.rows.edges]
    constructor
    · rintro ⟨a,b,he,rfl,rfl⟩
      exact ⟨D.iso a,D.iso b,(hc _ _).mpr ((apply_covBy_apply_iff D.iso).mpr he),
        by simp [f],by simp [f]⟩
    rintro ⟨a,b,he,ha,hb⟩
    exact ⟨D.iso.symm a,D.iso.symm b,(apply_covBy_apply_iff D.iso.symm).mpr
      ((hc _ _).mp he),ha,hb⟩
  intro a b
  exact (D.rows.path_iff (D.iso.symm a) (D.iso.symm b)).trans D.iso.symm.le_iff_le

end FiniteHilbert.Segre.Kronecker
