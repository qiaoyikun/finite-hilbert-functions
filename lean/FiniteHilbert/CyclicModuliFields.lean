import FiniteHilbert.TwistedCyclicLift
import FiniteHilbert.CyclicIncomingCounts

/-! The cyclic lift preserves the field of moduli, the closed class field and the parameter count. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
open Parameters
variable {D : BinaryForms.Diagram H n}
variable (hD : BinaryForms.Marked.Equivariant D) (hn : 2 ≤ n)
variable (k : Subfield ℂ)

include hD

theorem lift_stabilizer (σ : ℂ ≃+* ℂ) (v : Classes H) :
    twistOrder σ _ (liftClass D hn v) = liftClass D hn v ↔ twistOrder σ _ v = v := by
  rw [twisted_lift σ hD,(lift_injective D hn).eq_iff]

theorem lift_moduli (v : Classes H) :
    moduliField k (liftClass D hn v) = moduliField k v := by
  ext z
  simp only [mem_moduliField,lift_stabilizer hD]

theorem lift_field (v : Classes H) :
    classField k (liftClass D hn v) = classField k v := by
  rw [classField_moduliField,classField_moduliField,lift_moduli hD]

theorem lift_count (v : Classes H) :
    count k (liftClass D hn v) = count k v :=
  count_eq_of_field (lift_field hD hn k v)

end FiniteHilbert.Segre.Determinants
