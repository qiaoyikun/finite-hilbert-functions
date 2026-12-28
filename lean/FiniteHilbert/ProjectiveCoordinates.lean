import FiniteHilbert.ProjectiveMoves
import FiniteHilbert.ProductFamilies
import FiniteHilbert.TerminalExtend

/-!
# Polynomial dependence on the linear part

The action on the last layer is polynomial in the matrix entries by
evaluation on pure powers. On a fixed complement use the identity.
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H : HF} {Ω : Type} {f : Ω → Move H} {g : Ω → Change H}

theorem polynomial_change (g : Ω → Change H) (v : Vec (embDim H)) (i) :
    PolyOn (entries ∘ g) (fun t ↦ g t v i) := by
  refine (PolyOn.sum (f := fun t j ↦ v j * entries (g t) (j,i))
    (fun j ↦ (PolyOn.const _ _).mul (.coord (entries ∘ g) (j,i)))).congr fun t ↦ ?_
  conv_rhs => rw [← expand v]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,entries]

theorem polynomial_action (hf : ∀ t, Acts (f t) (g t))
    (L : Dual ℂ (W H)) (z : W H) :
    PolyOn (entries ∘ g) (fun t ↦ L (action (f t) z)) := by
  have hz : z ∈ Submodule.span ℂ (Set.range (purePower H)) := by rw [power_span]; trivial
  let A (t : Ω) : Dual ℂ (W H) := L.comp (action (f t)).toLinearMap
  change PolyOn _ (fun t ↦ A t z)
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v,rfl⟩ := hw
    change PolyOn _ (fun t ↦ L (action (f t) (purePower H v)))
    apply polynomial_of_sample (w := fun t ↦ action (f t) (purePower H v))
    intro u
    refine ((polynomial_linear (y := fun t ↦ g t v) (polynomial_change g v)
      (SymSq.dual _ u)).pow (lastDegree H)).congr fun t ↦ ?_
    rw [hf t,sample_power,SymSq.dual_symm]
  | zero => exact (PolyOn.const _ (0 : ℂ)).congr fun t ↦ by rw [map_zero]
  | add a b _ _ ha hb => exact (ha.add hb).congr fun t ↦ by rw [map_add]
  | smul c a _ ha =>
    exact ((PolyOn.const _ c).mul ha).congr fun t ↦ by rw [map_smul,smul_eq_mul]

theorem polynomial_extension (hf : ∀ t, Acts (f t) (g t))
    (L : Dual ℂ (Trunc H)) (z : Trunc H) :
    PolyOn (entries ∘ g) (fun t ↦ L (prolong (action (f t)).toLinearMap z)) := by
  let w := retract (W H) z
  have hp := polynomial_action hf (L.comp (W H).subtype) w
  refine ((PolyOn.const _ (L z)).add (hp.sub (.const _ (L w.val)))).congr fun t ↦ ?_
  rw [prolong_apply,map_add,Submodule.coe_sub,map_sub]
  rfl

end FiniteHilbert.Terminal
