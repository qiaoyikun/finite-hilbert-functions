import FiniteHilbert.NestedMinors
import FiniteHilbert.NestedChoice
import FiniteHilbert.ProductOrderBound
import FiniteHilbert.JointFrame

/-! Nested witnesses give convexity without a normal form for the operator. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}
variable {k : ℕ} {T : Op K n}

def ExactOrder (T : Op K n) (k a : ℕ) : Prop :=
  ∀ r, r ≤ a ↔ ∀ (v : Fin k → Fin n → K) l, X^r ∣ operatorMinor T v l

variable {a b c : ℕ}

theorem ExactOrder.attain (ha : ExactOrder T k a) :
    ∃ l, ∃ v : Fin k → Fin n → K, operatorMinor T v l ∉ multiples (X^(a+1)) := by
  have h := mt (ha (a+1)).mpr (Nat.not_succ_le_self a)
  push_neg at h
  obtain ⟨v,l,hl⟩ := h
  exact ⟨l,v,fun he ↦ hl ((mem_multiples _ _).mp he)⟩

theorem ExactOrder.convex [Infinite K] (ha : ExactOrder T k a) (hb : ExactOrder T (k+1) b)
    (hc : ExactOrder T (k+2) c) : b+b ≤ a+c := by
  obtain ⟨l,hl⟩ := ha.attain
  obtain ⟨w,hw⟩ := hc.attain
  let e : Fin k → Fin (k+2) := Fin.succ ∘ Fin.succ
  have he : Function.Injective e := Fin.succ_injective _ |>.comp (Fin.succ_injective _)
  obtain ⟨v,hv,hz⟩ := nested_choice T he l w _ _ hl hw
  rw [mem_multiples] at hv hz
  apply product_order hv hz
  rw [pow_add]
  exact nested_product T _ ((hb b).mp le_rfl) v l w

end FiniteHilbert.PencilIndex
