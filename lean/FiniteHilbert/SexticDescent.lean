import FiniteHilbert.SexticPairs
import FiniteHilbert.IndependentSimple

/-! A pair of explicit sextics realizing opposite descent with identical
weighted Galois actions on their marked roots. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {k L : Subfield ℂ}
open Complex
open Moments
namespace Six
local notation "ℚ₀" => RingHom.fieldRange (algebraMap ℚ ℂ)

theorem sextics (k : Subfield ℂ) (hk : k ≤ realBase) :
    distinct ordinary = 6 ∧ distinct opposite = 6 ∧
    QuadraticMarks k (by decide : 2 ≤ 6) ordinary ∧
    QuadraticExample k (by decide : 2 ≤ 6) opposite ∧
    (∀ t r, Separates ordinary t → Separates opposite r → SameRootAction ordinary opposite t r) ∧
    HasForm ℤ ((relationDiagram (by decide : 2 ≤ 6)).map ordinary) ∧
    HasForm ℤ ((outputDiagram (by decide : 2 ≤ 6)).map ordinary) ∧
    ¬ HasForm ℝ ((relationDiagram (by decide : 2 ≤ 6)).map opposite) ∧
    ¬ HasForm ℝ ((outputDiagram (by decide : 2 ≤ 6)).map opposite) := by
  have h₁ := simple_support first_rigid.1
  have h₂ := simple_support second_rigid.1
  have hd : 2 ≤ 6 := by decide
  have hf := paired.fields hd (by omega) hk
  exact ⟨h₁,h₂,hf.1,hf.2,fun _ _ ↦ paired.equivariant,
    (paired.integral hd).1,(paired.integral hd).2,
    paired.antipodal.no_real second_rigid.2 (by omega) hd⟩

theorem rational_tables :
    ∃ t r, ∃ B C : Grid ℚ, First ordinary t ∧ First opposite r ∧
      send (Rat.castHom ℂ) B = packet ordinary t ∧
      send (Rat.castHom ℂ) C = packet opposite r ∧
      SameRootAction ordinary opposite t r ∧
      ∀ q : ℚ, modelTables? 6 B q = none ∧ modelTables? 6 C q = none := by
  obtain ⟨_,_,h₁,h₂,he,_⟩ := sextics ℚ₀ rational_real
  obtain ⟨t,B,ht,hB,_,_,hb⟩ := h₁.table
  obtain ⟨r,C,hr,hC,_,_,hc⟩ := h₂.toQuadraticMarks.table
  exact ⟨t,r,B,C,ht,hr,hB,hC,he _ _ ht.1 hr.1,fun q ↦ ⟨hb q,hc q⟩⟩

end Six

end FiniteHilbert.BinaryForms.Ordered
