import FiniteHilbert.QuadraticDual
import FiniteHilbert.RelativeImageRank

/-!
# Substitution killing the shifted image on quadratic forms
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

variable {H : HF} {n : ℕ} {t : ℂ}
variable (hd : lastDegree H = 2)

def substitute (P : Module.End ℂ (Vec n)) : Poly n →ₐ[ℂ] Poly n :=
  aeval (fun i ↦ linearForm (P (basisVector i)))

theorem sub_letter (P : Module.End ℂ (Vec n)) (x : Vec n) :
    substitute P (linearForm x) = linearForm (P x) := by
  change _ = Cubic.letter n (P x)
  conv_rhs => rw [← Parameters.sum_basis x]
  simp only [map_sum,map_smul]
  simp only [substitute,linearForm,map_sum,map_smul,aeval_X]
  rfl

theorem letter_ne {x : Vec n} (h : x ≠ 0) : linearForm x ≠ 0 := by
  intro he
  apply h
  funext i
  rw [← read_linear x i,he,map_zero]
  rfl

variable {h : 2 ≤ lastDegree H} {T : Square (embDim H)}
variable {P : Module.End ℂ (Vec (embDim H))}

include hd in
theorem sub_product (hp : LinearMap.ker P = LinearMap.range (letters T - (t/2) • 1))
    (x y : Vec (embDim H)) :
    substitute P (((induced h T - t • 1) (product hd x y)).val) = 0 := by
  have hp' (v : Vec (embDim H)) : P (letters T v) = (t/2) • P v := by
    have he : (letters T - (t/2) • 1) v ∈ LinearMap.ker P := hp.symm ▸
      (show (letters T - (t/2) • 1) v ∈ LinearMap.range (letters T - (t/2) • 1)
        from ⟨v,rfl⟩)
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,
      Module.End.one_apply,map_sub,map_smul,sub_eq_zero] at he
    exact he
  have h₁ (v : Vec (embDim H)) : linearForm ((t/2) • P v) = (t/2) • linearForm (P v) :=
    map_smul (Cubic.letter _) _ _
  rw [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,product_action]
  simp only [Submodule.coe_sub,Submodule.coe_add,Submodule.coe_smul_of_tower,product,
    map_sub,map_add,map_smul,map_mul,sub_letter,hp',h₁,smul_mul_assoc,mul_smul_comm]
  rw [← add_smul,add_halves,sub_self]

include hd in
theorem sub_image (hp : LinearMap.ker P = LinearMap.range (letters T - (t/2) • 1))
    (v : Flow.Forms (embDim H) (lastDegree H))
    (hv : v ∈ LinearMap.range (induced h T - t • 1)) :
    substitute P v.val = 0 := by
  let X := Terminal.Forms H
  let L := ((substitute P).toLinearMap.comp X.subtype).comp (induced h T - t • 1)
  obtain ⟨g,hg⟩ := LinearMap.exists_extend L
  have hspan : Submodule.span ℂ
      (Set.range fun x : Vec (embDim H) ↦ linearForm x ^ lastDegree H) ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    rw [hd]
    change g (linearForm x ^ 2) = 0
    rw [sq]
    exact (DFunLike.congr_fun hg (product hd x x)).trans (sub_product hd (h := h) hp x x)
  obtain ⟨w,rfl⟩ := hv
  exact (DFunLike.congr_fun hg w).symm.trans
    (show g w.val = 0 from hspan (forms_span (H := H) w.property))

def productLeft (x : Vec (embDim H)) :
    Vec (embDim H) →ₗ[ℂ] Flow.Forms (embDim H) (lastDegree H) where
  toFun y := product hd x y
  map_add' y z := by
    have ha : linearForm (y+z) = linearForm y + linearForm z := map_add (Cubic.letter _) y z
    exact Subtype.ext (by simp only [product,Submodule.coe_add,ha,mul_add])
  map_smul' c y := by
    have ha : linearForm (c • y) = c • linearForm y := map_smul (Cubic.letter _) c y
    exact Subtype.ext (by simp only [product,Submodule.coe_smul_of_tower,ha,mul_smul_comm,
      RingHom.id_apply])

theorem product_mem_eigen {x y : Vec (embDim H)}
    (hx : x ∈ LinearMap.ker (letters T - (t/2) • 1))
    (hy : y ∈ LinearMap.ker (letters T - (t/2) • 1)) :
    productLeft hd x y ∈ (induced h T).eigenspace t := by
  rw [Module.End.mem_eigenspace_iff]
  simp only [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,
    Module.End.one_apply,sub_eq_zero] at hx hy
  change induced h T (product hd x y) = t • product hd x y
  rw [product_action,hx,hy]
  have h₁ (v : Vec (embDim H)) : linearForm ((t/2) • v) = (t/2) • linearForm v :=
    map_smul (Cubic.letter _) _ _
  apply Subtype.ext
  simp only [product,Submodule.coe_add,Submodule.coe_smul_of_tower,h₁,smul_mul_assoc,
    mul_smul_comm]
  rw [← add_smul,add_halves]

theorem detect_product {x : Vec (embDim H)}
    (hx : x ∉ LinearMap.range (letters T - (t/2) • 1))
    (y : Vec (embDim H))
    (hy : productLeft hd x y ∈ LinearMap.range (induced h T - t • 1)) :
    y ∈ LinearMap.range (letters T - (t/2) • 1) := by
  obtain ⟨P,hp⟩ := kernel_model (LinearMap.range (letters T - (t/2) • 1))
  have he := sub_image hd hp _ hy
  change substitute P (linearForm x * linearForm y) = 0 at he
  rw [map_mul,sub_letter,sub_letter] at he
  rw [← hp,LinearMap.mem_ker] at hx ⊢
  exact by_contra fun hn ↦ mul_ne_zero (letter_ne hx) (letter_ne hn) he

end FiniteHilbert.Terminal.Quadrics
