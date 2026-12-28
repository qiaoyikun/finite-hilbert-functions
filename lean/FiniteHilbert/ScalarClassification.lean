import FiniteHilbert.ScalarBound
import FiniteHilbert.ScalarFibres

/-! An order classification of the long scalar diagrams over
arbitrary subfields, independent of the allowed tail length. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.LongScalar
open scoped Classical
open BinaryForms BinaryForms.Marked Parameters Descent
variable {n e f : ℕ} (he : n+2 < e) {k L : Subfield ℂ}
variable {a b : Space n e}

namespace Projection

variable {p : Profiles (deg n)} {x : Space n e} {y : Space n f} (hf : n+2 < f)
open Presentation

include he in
theorem diagram_card (k : Subfield ℂ) (h : 3 ≤ n) : Nonempty (vertices k n e ≃ k) := by
  let u : Vec 3 := fun i ↦ (i.val : ℂ)
  have hi : Function.Injective u := fun _ _ ht ↦ Fin.ext (Nat.cast_injective (R := ℂ) ht)
  let x : Punctured he := ⟨_,algebra_ne (lower n) he (by omega) u⟩
  let p := (target n).key (map he x)
  have hs : 4 ≤ p.val.1 := by
    obtain ⟨v,hv,hs,_⟩ := project_of_eq (target n) he (hn n) (x := x) (u := u) rfl h
    unfold p map
    rw [hv,Diagram.key_map]
    change 4 ≤ distinct v
    rw [hs,simple_support hi]
  obtain ⟨j⟩ := fibre_large he k (p := p) ⟨_,key_val he x⟩ hs
  let g : k → Space n e := fun t ↦ (j.symm t).val.val
  have hg : Function.Injective g :=
    fun _ _ hh ↦ j.symm.injective (Subtype.ext (Subtype.ext hh))
  exact card_of_parameters g (fun t ↦ (j.symm t).val.property)
    (fun a ↦ (Set.finite_singleton a).preimage hg.injOn) (models_algebraic k _)

theorem isomorphic (fields : 3 ≤ n → Nonempty (k ≃ L)) :
    ∃ j : vertices k n e ≃o vertices L n f, (∀ a, key he a.val = key hf (j a).val) ∧
      (∀ a, fiberDimension a.val + f = fiberDimension (j a).val + e) ∧
      ∀ a b, Arrow (j a).val (j b).val ↔ Arrow a.val b.val := by
  obtain ⟨q,hq⟩ := biject he hf fields
  let j : vertices k n e ≃o vertices L n f := {
    toEquiv := q
    map_rel_iff' := by
      intro a b
      have ht : a < b ↔ q a < q b := strict he hf (hq a) (hq b)
      rw [le_iff_lt_or_eq,le_iff_lt_or_eq,← ht,q.injective.eq_iff] }
  refine ⟨j,hq,fun a ↦ shift he hf (hq a),?_⟩
  intro a b
  rw [← induced_arrow hf L,← induced_arrow he k]
  exact apply_covBy_apply_iff j

include he in
theorem classification {m : ℕ} (hg : m+2 < f) (k L : Subfield ℂ) :
    Nonempty (vertices k n e ≃o vertices L m f) ↔ n = m ∧ (n ≤ 2 ∨ Nonempty (k ≃ L)) := by
  constructor
  · rintro ⟨j⟩
    obtain rfl := bound_eq he hg j
    refine ⟨rfl,or_iff_not_imp_left.mpr fun h ↦ ?_⟩
    obtain ⟨g⟩ := diagram_card he k (by omega)
    obtain ⟨q⟩ := diagram_card hg L (by omega)
    exact ⟨g.symm.trans (j.toEquiv.trans q)⟩
  rintro ⟨rfl,hh⟩
  obtain ⟨j,_⟩ := isomorphic he hg (k := k) (L := L) (fun h ↦ hh.resolve_left (by omega))
  exact ⟨j⟩

end Projection

end FiniteHilbert.LongScalar
