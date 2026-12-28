import FiniteHilbert.SupportBasis
import FiniteHilbert.TwoStepDual

/-!
# No second drop at the same quadratic weight for a split eigenbasis
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

variable {H : HF} {n : ℕ} {t : ℂ}
variable (hd : lastDegree H = 2)

variable {h : 2 ≤ lastDegree H} {T : Square (embDim H)} {s : ℂ}

theorem product_eigen {x y : Vec (embDim H)} {a b : ℂ}
    (ha : letters T x = a • x) (hb : letters T y = b • y) :
    induced h T (product hd x y) = (a+b) • product hd x y := by
  rw [product_action,ha,hb,add_smul]
  have hx : linearForm (a • x) = a • linearForm x := map_smul (Cubic.letter _) _ _
  have hy : linearForm (b • y) = b • linearForm y := map_smul (Cubic.letter _) _ _
  apply Subtype.ext
  simp only [product,Submodule.coe_add,Submodule.coe_smul_of_tower,hx,hy,smul_mul_assoc,
    mul_smul_comm]

theorem probe_on_eigen {V : Type} [AddCommGroup V] [Module ℂ V] {D : Module.End ℂ V}
    {x : V} {a : ℂ} (f : pairDual D t t) (hx : D x = a • x) :
    f.val ((D-t • 1) x) = 0 := by
  have he : f.val (twiceShift D t t x) = 0 :=
    DFunLike.congr_fun (LinearMap.mem_ker.mp f.property) x
  have hr : (D-t • 1) x = (a-t) • x := by
    rw [LinearMap.sub_apply,hx,LinearMap.smul_apply,Module.End.one_apply,sub_smul]
  by_cases ha : a = t
  · rw [hr,ha,sub_self,zero_smul,map_zero]
  rw [twiceShift,LinearMap.comp_apply,hr,map_smul,map_smul,smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr ha)

theorem span_row {V ι : Type} [AddCommGroup V] [Module ℂ V] {v : ι → V}
    (hs : Submodule.span ℂ (Set.range v) = ⊤)
    (f : Dual ℂ V) (he : ∀ i, f (v i) = 0) (x : V) : f x = 0 := by
  have hl : Submodule.span ℂ (Set.range v) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact he i
  rw [hs] at hl
  exact hl Submodule.mem_top

include hd in
theorem no_repeat (hs : embDim H ≤ (support T).ncard) (t : ℂ) :
    remainder (induced h T) t t = 0 := by
  obtain ⟨v,hv,he⟩ := support_span hs
  let D := induced h T
  have hl : pairDual D t t ≤ (Module.End.eigenspace D.dualMap t) := by
    intro f hf
    let F := D - t • 1
    have hw : f.comp F ∈ Module.End.eigenspace D.dualMap t := by
      rw [Module.End.mem_eigenspace_iff]
      apply LinearMap.ext
      intro x
      have hh : f (F (F x)) = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp hf) x
      change f (F (D x)) = t • f (F x)
      change f (F ((D - t • 1) x)) = 0 at hh
      rw [show (D - t • 1) x = D x - t • x from rfl,
        map_sub,map_smul,map_sub,map_smul,sub_eq_zero] at hh
      exact hh
    have hz : (⟨_,hw⟩ : Module.End.eigenspace D.dualMap t) = 0 := by
      apply eval_zero (hd' := h) (T := T) hd
      refine Subtype.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_)
      change evaluate hd (f.comp F) x y = 0
      apply span_row hv (evaluate hd (f.comp F) x)
      intro j
      apply span_row hv ((evaluate hd (f.comp F)).flip (v j))
      intro i
      exact probe_on_eigen (D := D) (t := t) ⟨_,hf⟩ (product_eigen hd (he i) (he j))
    rw [Module.End.mem_eigenspace_iff]
    apply LinearMap.ext
    intro x
    have hh : f (F x) = 0 := DFunLike.congr_fun (congrArg Subtype.val hz) x
    rw [show F = D-t • 1 from rfl,LinearMap.sub_apply,LinearMap.smul_apply,
      Module.End.one_apply,map_sub,map_smul,sub_eq_zero] at hh
    exact hh
  have he' := Submodule.finrank_mono hl
  rw [probe_dimension,Cubic.dual_dimension] at he'
  change remainder D t t = 0
  omega

end FiniteHilbert.Terminal.Quadrics
