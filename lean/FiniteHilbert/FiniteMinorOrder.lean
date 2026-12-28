import FiniteHilbert.MinorInclusionTest
import FiniteHilbert.OperatorMaximum

/-! The extended common order on the regular locus is the exact operator order. -/
noncomputable section
open HilbertModality Module Polynomial FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.PencilIndex
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

open FiniteHilbert.Segre
open scoped ENat

def orderAt (A : Projection n 2) (t : ℂ) (k : ℕ) : ℕ :=
  (commonOrder t (system A k)).toNat

theorem coe_orderAt (h : Regular (tensor A) first) (t : ℂ) (hk : k ≤ n) :
    (orderAt A t k : ℕ∞) = commonOrder t (system A k) :=
  ENat.coe_toNat (ne_top_of_le_ne_top (ENat.coe_ne_top k) (order_bound h hk t))

theorem orderAt_exact (h : Regular (tensor A) first) (t : ℂ) (hk : k ≤ n) :
    ExactOrder (shift (op h) t) k (orderAt A t k) := by
  intro r
  rw [← ENat.coe_le_coe,coe_orderAt h t hk,le_commonOrder (polynomial_space h hk t)]
  constructor
  · intro hs v l
    let w := h.pairing.symm ∘ l
    have hw : h.pairing ∘ w = l := funext fun i ↦ h.pairing.apply_symm_apply (l i)
    rw [← hw]
    simpa only [pow_zero,one_mul] using
      (local_iff (e := 0) (r := r) (ratio_minor h v w t)).mp (hs (mem A v w))
  intro hs
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨v,w⟩,rfl⟩
  apply (local_iff (ratio_minor h v w t)).mpr
  rw [pow_zero,one_mul]
  exact hs v _

end FiniteHilbert.SymSq.Minors
