import FiniteHilbert.TerminalChanges
import FiniteHilbert.TerminalHomogeneous

/-!
# Products of linear forms and arbitrary linear changes
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic
namespace FiniteHilbert.Terminal

variable {H : HF}

theorem sample_action {f : Move H} {g : Change H} (hg : Acts f g)
    (w : W H) (y : Vec (embDim H)) :
    sample y (action f w) = sample (SymSq.transpose g y) w := by
  have e : (sample y).comp (action f).toLinearMap = sample (SymSq.transpose g y) := by
    apply power_ext
    intro x
    change sample y (action f _) = _
    rw [hg,sample_power,sample_power,SymSq.dual_symm,
      SymSq.dual_symm x,SymSq.dual_transpose]
  exact DFunLike.congr_fun e w

abbrev Factors (H : HF) := Fin (lastDegree H) → Vec (embDim H)

def product (H : HF) (x : Factors H) : W H :=
  homogeneousEquiv H ⟨∏ i, linearForm (x i),by
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i ↦ linearForm (x i)) (fun _ ↦ 1) (fun i _ ↦ linearForm_homogeneous (x i))⟩

theorem sample_product (x : Factors H) (v : Vec (embDim H)) :
    sample v (product H x) = ∏ i, SymSq.dual _ (x i) v := by
  simp [product,sample_form,map_prod,eval_linear]

theorem action_product {f : Move H} {g : Change H} (hg : Acts f g) (x : Factors H) :
    action f (product H x) = product H (g ∘ x) := by
  apply sample_separates
  intro v
  rw [sample_action hg,sample_product,sample_product]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [SymSq.dual_symm,SymSq.dual_transpose,SymSq.dual_symm]
  rfl

theorem product_perm (x : Factors H) (σ : Equiv.Perm (Fin (lastDegree H))) :
    product H (x ∘ σ) = product H x := by
  apply sample_separates
  intro v
  rw [sample_product,sample_product]
  exact Equiv.prod_comp σ (fun i ↦ SymSq.dual _ (x i) v)

theorem product_smul (x : Factors H) (c : Vec (lastDegree H)) :
    product H (fun i ↦ c i • x i) = (∏ i, c i) • product H x := by
  apply sample_separates
  intro v
  simp only [map_smul,sample_product,LinearMap.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]

end FiniteHilbert.Terminal
