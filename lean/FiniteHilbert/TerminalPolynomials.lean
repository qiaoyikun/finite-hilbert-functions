import FiniteHilbert.TerminalProjections
import FiniteHilbert.TerminalExtend

/-!
# Linear expressions in normalized quotient coordinates
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H : HF} {u : Marks H} {Ω ι : Type} {x : Ω → ι → ℂ}

theorem polynomial_at (z : Trunc H) (i : QuotIndex H) :
    PolyOn (chartCoords (u := u)) (fun a ↦ a.q z i) := by
  have hz : z ∈ Submodule.span ℂ (Set.range (wordValue H)) := by
    rw [wordValue_span]
    trivial
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    exact PolyOn.coord chartCoords (w,i)
  | zero => simpa using PolyOn.const (chartCoords (u := u)) 0
  | add x y _ _ hx hy =>
    refine (hx.add hy).congr fun a ↦ ?_
    rw [map_add,Pi.add_apply]
  | smul c x _ hx =>
    refine ((PolyOn.const _ c).mul hx).congr fun a ↦ ?_
    rw [map_smul,Pi.smul_apply,smul_eq_mul]

theorem polynomial_section (u : Marks H) (L : Dual ℂ (Trunc H))
    {f : Ω → Vec (radicalDim H + 1)} (hp : ∀ i, PolyOn x (fun t ↦ f t i)) :
    PolyOn x (fun t ↦ L (sectionMap u (f t))) := by
  have h (i) := (hp i).mul (PolyOn.const _ (L (u i)))
  refine (PolyOn.sum (f := fun t i ↦ f t i * L (u i)) h).congr fun t ↦ ?_
  simp only [section_apply,map_sum,map_smul,smul_eq_mul]

theorem polynomial_residual (L : Dual ℂ (Trunc H)) (z) :
    PolyOn (chartCoords (u := u)) (fun a ↦ L (residual a z)) := by
  have hf := polynomial_section (x := chartCoords (u := u)) u L
    (f := fun a : Entry u ↦ a.q z) (polynomial_at (u := u) z)
  refine ((PolyOn.const _ (L z)).sub hf).congr fun a ↦ ?_
  rw [residual_apply,map_sub]

theorem Shape.polynomial_restrict {r : ℕ} (h : Shape H r) (L : Dual ℂ (W H)) (z) :
    PolyOn (chartCoords (u := u)) (fun a ↦ L (h.restrict a z)) := by
  refine (polynomial_residual (L.comp (retract (W H))) z.val).congr fun a ↦ ?_
  change L (retract _ (h.restrict a z).val) = _
  rw [retract_val]

end FiniteHilbert.Terminal
