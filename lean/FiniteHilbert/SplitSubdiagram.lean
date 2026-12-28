import FiniteHilbert.FieldCardinality
import FiniteHilbert.AntipodalArithmetic
import FiniteHilbert.ProfileOrder
import FiniteHilbert.RationalForm

/-! Strict specializations are split over every base. Omitting
nonsplit classes cannot create covers. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical
open Presentation

variable {H : HF} {d : ℕ} {u v w : Vec d} {x y z : Classes H}
open Parameters Descent
variable {k : Subfield ℂ}
variable (D : Diagram H d) {S : Set (Classes H)}
local notation "ℚ₀" => RingHom.fieldRange (algebraMap ℚ ℂ)

theorem split_relations (hd : 2 ≤ d) (k : Subfield ℂ) :
    (relationDiagram hd).split k ⊆ models k (relations d) := by
  rintro _ ⟨v,hv,rfl⟩
  exact (Ordered.coordinates_models hd hv).1

theorem split_outputs (hd : 2 ≤ d) (k : Subfield ℂ) :
    (outputDiagram hd).split k ⊆ models k (outputs d) := by
  rintro _ ⟨v,hv,rfl⟩
  exact (Ordered.coordinates_models hd hv).2

theorem integral_models (H : HF) : {a : Classes H | HasForm ℤ a} = models ℚ₀ H := by
  ext a
  exact integral_iff_rational.trans (fieldRange_iff ℚ)

theorem Diagram.lower_split (hd : 0 < d) (k : Subfield ℂ) (h : x < y) :
    x ∈ D.split k := by
  obtain ⟨u,rfl⟩ := D.onto x
  obtain ⟨v,rfl⟩ := D.onto y
  apply D.split_few
  rw [D.strict hd] at h
  rcases h with h|h <;> omega

theorem integral_below_relation (hd : 2 ≤ d) {a b : Classes (relations d)} (h : a < b) :
    HasForm ℤ a := by
  have hf := split_relations hd ℚ₀ ((relationDiagram hd).lower_split (by omega) ℚ₀ h)
  rw [← integral_models] at hf
  exact hf

theorem integral_below_output (hd : 2 ≤ d) {a b : Classes (outputs d)} (h : a < b) :
    HasForm ℤ a := by
  have hf := split_outputs hd ℚ₀ ((outputDiagram hd).lower_split (by omega) ℚ₀ h)
  rw [← integral_models] at hf
  exact hf

theorem Diagram.lower (hd : 0 < d) (h : D.split k ⊆ S) : IsLowerSet S := by
  intro a b he ha
  rcases he.eq_or_lt with rfl|hl
  · exact ha
  exact h (D.lower_split hd k hl)

theorem Diagram.induced_arrow (hd : 0 < d) (h : D.split k ⊆ S) (a b : S) :
    Arrow a b ↔ Arrow a.val b.val := by
  constructor
  · intro ha
    exact ⟨ha.1,fun c hl hu ↦ ha.2 (c := ⟨c,h (D.lower_split hd k hu)⟩) hl hu⟩
  exact fun ha ↦ ⟨ha.1,fun c ↦ ha.2 (c := c.val)⟩

theorem Diagram.fresh (hd : 0 < d) (k : Subfield ℂ) (hx : x ∉ D.split k)
    (B : Set (Classes H)) (hb : B.Finite) :
    ∃ y ∈ D.split k, y ∉ B ∧ Twins x y := by
  obtain ⟨u,rfl⟩ := D.onto x
  have hs : 4 ≤ distinct u := Nat.lt_of_not_ge fun h ↦ hx (D.split_few k h)
  obtain ⟨y,⟨hy,v,hv,rfl⟩,hn⟩ := Set.not_subset.mp
    (show ¬D.split k ∩ D.profileSet u ⊆ B from fun h ↦ D.split_many k hs (hb.subset h))
  exact ⟨_,hy,hn,D.twins hd hv⟩

end FiniteHilbert.BinaryForms
