import FiniteHilbert.MixedMinors
import FiniteHilbert.MultilinearGenerators
import FiniteHilbert.SmithAttainment
import FiniteHilbert.OperatorQuotient

/-! The weighted minor divisibility test recovers all kernel dimensions. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}

variable {T : Op K n} {j k r : ℕ}

theorem cutoff (T : Op K n) (j : ℕ) : Cutoff (lattice T j) j := contains_power T j

theorem Bound.le (h : Bound T j r) : r ≤ finrank K (ker (T^j)) := by
  rw [← dimension,← (cutoff T j).full_iff]
  intro u hu
  rw [← Ideal.mem_span_singleton]
  refine on_span Matrix.detRowAlternating.toMultilinearMap (generators T j) _ ?_ u hu
  intro v hv
  have hd := h.mixed (le_refl n) v (fun i ↦ i) hv
  rw [Nat.sub_self,mul_zero,pow_zero,one_mul] at hd
  exact Ideal.mem_span_singleton.mpr hd

theorem alternates (hr : r ≤ finrank K (ker (T^j)))
    (a : Alt K n k) (v : Fin k → Fin n → K) :
    X^r ∣ X^(j*(n-k)) * a (relation T ∘ v) := by
  rw [← dimension] at hr
  exact (pow_dvd_pow X hr).trans ((cutoff T j).weighted a _ fun i ↦
    Submodule.subset_span (Or.inl ⟨v i,rfl⟩))

theorem bound_iff (T : Op K n) (j r : ℕ) :
    Bound T j r ↔ r ≤ finrank K (ker (T^j)) := by
  refine ⟨Bound.le,?_⟩
  intro hr k _ v I
  let p : Col K n →ₗ[K[X]] Col K k := LinearMap.pi fun i ↦ LinearMap.proj (I i)
  exact alternates hr (Matrix.detRowAlternating.compLinearMap p) v

end FiniteHilbert.PencilIndex
