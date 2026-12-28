import FiniteHilbert.LongScalarSamples
import FiniteHilbert.LongScalarCriterion

/-! Polynomial curves may be tested after evaluation at each scalar. -/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}
open Polynomial Filter

theorem prod_curve {ι : Type} {f : ι → ℂ → ℂ}
    (hf : ∀ i, ScalarCurve (f i)) (s : Finset ι) :
    ScalarCurve (fun t ↦ ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using ScalarCurve.const 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).mul ih

theorem linear_curve {F : ℂ → Slice n} (L : Dual ℂ (Slice n))
    (h : ∀ z : ℂ, ScalarCurve (fun t ↦ (F t).val.eval z)) :
    ScalarCurve (fun t ↦ L (F t)) := by
  have hm : L ∈ Submodule.span ℂ (Set.range (probe n)) := by rw [probe_span]; trivial
  induction hm using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨z,rfl⟩ := hl
    exact h z.val
  | zero => exact ScalarCurve.const _
  | add _ _ _ _ hl hm => exact hl.add hm
  | smul c _ _ hl => exact (ScalarCurve.const _).mul hl

theorem row_curve {F : ℂ → ℂ[X]} (hd : ∀ t, (F t).natDegree ≤ n)
    (h : ∀ z, ScalarCurve (fun t ↦ (F t).eval z)) (i : ℕ) :
    ScalarCurve (fun t ↦ rows (decode n (F t)) i) := by
  by_cases hi : i < 2
  · simp only [rows,hi,if_true]
    exact ScalarCurve.const _
  let G : ℂ → Slice n := fun t ↦ ⟨F t,mem_degreeLT.mpr (by
    apply lt_of_le_of_lt degree_le_natDegree
    exact_mod_cast Nat.lt_succ_of_le (hd t))⟩
  have hc : ScalarCurve (fun t ↦ (F t).coeff (i-2)) :=
    linear_curve (F := G) ((lcoeff ℂ (i-2)).comp (degreeLT ℂ (n+1)).subtype) h
  simp only [rows,hi,if_false,decode,div_eq_mul_inv]
  exact hc.mul (ScalarCurve.const _)

theorem arc (hd : 2 ≤ d) (he : d ≤ e) {F : ℂ → ℂ[X]} {a : Classes (hilbert d e)}
    (hF : ∀ t, (F t).natDegree ≤ d-2) (h : ∀ z, ScalarCurve (fun t ↦ (F t).eval z))
    (ha : ∀ t, t ≠ 0 → atPolynomial hd he (F t) = a) : atPolynomial hd he (F 0) ≤ a := by
  obtain ⟨s,rfl⟩ := onto hd he a
  apply (ofLaw_le_iff (model hd he s) (model hd he (decode (d-2) (F 0)))).mpr
  refine closure_of_curve (ScalarTail.poly (frame hd he) (row_curve hF h)) ?_ 0
  filter_upwards [eventually_cofinite_ne (0 : ℂ)] with t ht
  exact (ofLaw_eq_iff _ _).mp (ha t ht).symm

end FiniteHilbert.LongScalar
