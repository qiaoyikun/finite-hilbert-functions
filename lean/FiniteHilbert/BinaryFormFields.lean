import FiniteHilbert.BinaryFormInputs
import FiniteHilbert.BinaryFields

/-!
# A field of definition from homogeneous coordinates
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

variable {L M : HF} {d q : ℕ}

theorem forms_of_full (hd : 2 ≤ d) (k : Subfield ℂ)
    {b : ℕ → ℂ} (hb : full (suffix d) b ≠ 0) (h : ∀ i, i ≤ d → b i ∈ k) :
    Descent.HasForm k (atForm hd b hb) ∧
    Descent.HasForm k ((duality hd).dual (atForm hd b hb)) := by
  classical
  obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp
    (mt (pivot_failure (b := b) hd (RingHom.id ℂ)).mp hb)
  have ha := (pivot_some hs).2
  rw [atForm_normalized hd hb ha]
  have he (q : ℕ) : coeffAt d b (s : ℂ) q ∈ k := by
    apply k.sum_mem
    intro i _
    exact k.mul_mem (k.mul_mem (natCast_mem k _) (h i.val (by omega)))
      (k.mul_mem (natCast_mem k _) (k.pow_mem (natCast_mem k _) _))
  exact forms_of_coefficients hd k (fun i ↦ k.div_mem (he i) (k.mul_mem (natCast_mem k _) (he 0)))

end FiniteHilbert.BinaryForms
