import FiniteHilbert.BinaryInputs

/-!
# Clearing denominators without factoring the relation

One change of scale handles both presentations by duality.
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal FiniteHilbert.Presentation
open HilbertModality.Binary (Gen)
namespace FiniteHilbert.BinaryForms

variable {L M : HF} {d : ℕ} {t : ℕ → ℂ}

variable {z : ℕ → ℂ} {r : ℂ}

theorem Satisfies.rescale {A : LocalModel} (h : Satisfies A d t)
    (hr : r ≠ 0) (hz : ∀ q, 0 < q → q ≤ d → z q = r^q * t q) :
    Satisfies A d z := by
  obtain ⟨x,y,hg,he⟩ := h
  have g := hg.scale ((isUnit_iff_ne_zero.mpr (inv_ne_zero hr)).map (algebraMap ℂ A.carrier))
  refine ⟨x,_,g,?_⟩
  refine Eq.trans (congrArg (x^d + ·) (Finset.sum_congr rfl ?_)) he
  intro i _
  have hi := hz (i.val+1) (by omega) i.isLt
  have hc : weight d z (i.val+1) * (r⁻¹)^(i.val+1) = weight d t (i.val+1) := by
    rw [weight,weight,hi,inv_pow]
    field_simp
    ring
  rw [← Algebra.smul_def,smul_pow,mul_smul_comm,smul_smul,hc]

theorem scale_classes (hd : 2 ≤ d) (hr : r ≠ 0)
    (hz : ∀ q, 0 < q → q ≤ d → z q = r^q * t q) :
    atRelation hd t = atRelation hd z ∧ atOutput hd t = atOutput hd z := by
  have he : atRelation hd t = atRelation hd z :=
    (atRelation_iff hd).mpr (((atRelation_iff hd).mp rfl).rescale hr hz)
  exact ⟨he,congrArg (duality hd).dual he⟩

end FiniteHilbert.BinaryForms
