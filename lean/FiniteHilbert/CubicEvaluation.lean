import FiniteHilbert.DualEquation
import FiniteHilbert.MatrixLetters
import FiniteHilbert.FormEigenspace

/-!
# Evaluation of dual eigenvectors on products of linear forms
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Cubic

variable {H : HF} {n : ℕ} {t : ℂ}

def letter (n : ℕ) : Vec n →ₗ[ℂ] Poly n where
  toFun := linearForm
  map_add' x y := by simp only [linearForm,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [linearForm,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      Finset.smul_sum,smul_smul]

theorem field_on_letter (T : Square n) (x : Vec n) :
    fieldMap n T (linearForm x) = linearForm (letters T x) := by
  rw [field_linear,letters_apply]
  change _ = letter n _
  rw [map_sum]
  simp only [map_smul]
  rfl

variable (hd : lastDegree H = 3)
include hd in
theorem product_mem (x y z : Vec (embDim H)) :
    linearForm x * linearForm y * linearForm z ∈ Terminal.Forms H := by
  unfold Terminal.Forms
  rw [hd]
  exact ((linearForm_homogeneous x).mul (linearForm_homogeneous y)).mul
    (linearForm_homogeneous z)

def product (x y z : Vec (embDim H)) : Flow.Forms (embDim H) (lastDegree H) :=
  ⟨_,product_mem hd x y z⟩

variable {hd' : 2 ≤ lastDegree H} {T : Square (embDim H)}

theorem product_action (x y z : Vec (embDim H)) :
    induced hd' T (product hd x y z) =
      product hd (letters T x) y z + product hd x (letters T y) z +
        product hd x y (letters T z) := by
  apply Subtype.ext
  simp only [induced_apply,product,Submodule.coe_add,Derivation.leibniz,smul_eq_mul,
    field_on_letter]
  ring

def evaluate (f : Module.End.eigenspace (induced hd' T).dualMap t) :
    Solution (letters T) t where
  val x y z := f.val (product hd x y z)
  first x y z := by
    apply congrArg f.val
    exact Subtype.ext (by simp only [product,mul_comm (linearForm x) (linearForm y)])
  last x y z := by
    apply congrArg f.val
    exact Subtype.ext (by simp only [product,mul_assoc,mul_comm (linearForm y) (linearForm z)])
  add x y z w := by
    rw [← map_add]
    apply congrArg f.val
    have ha : linearForm (x+y) = linearForm x + linearForm y := map_add (letter _) x y
    exact Subtype.ext (by simp only [product,Submodule.coe_add,ha,add_mul])
  smul c x y z := by
    rw [← smul_eq_mul,← map_smul]
    apply congrArg f.val
    have ha : linearForm (c • x) = c • linearForm x := map_smul (letter _) c x
    exact Subtype.ext (by simp only [product,Submodule.coe_smul_of_tower,ha,smul_mul_assoc])
  equation x y z := by
    rw [← map_add,← map_add,← product_action (hd' := hd')]
    exact DFunLike.congr_fun (Module.End.mem_eigenspace_iff.mp f.property) _

include hd in
theorem eval_injective {f : Module.End.eigenspace (induced hd' T).dualMap t}
    (hf : ∀ x, (evaluate hd f).val x x x = 0) : f = 0 := by
  obtain ⟨g,hg⟩ := LinearMap.exists_extend f.val
  have hspan : Submodule.span ℂ
      (Set.range fun x : Vec (embDim H) ↦ linearForm x ^ lastDegree H) ≤
      LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    rw [hd]
    change g (linearForm x ^ 3) = 0
    have hp : g (linearForm x * linearForm x * linearForm x) = 0 :=
      (DFunLike.congr_fun hg (product hd x x x)).trans (hf x)
    simpa only [pow_succ,pow_zero,one_mul] using hp
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  exact (DFunLike.congr_fun hg v).symm.trans
    (show g v.val = 0 from hspan (forms_span (H := H) v.property))

include hd in
theorem eigenspace_size {m : ℕ} (h : Bounds (letters T) t m) :
    finrank ℂ ((induced hd' T).eigenspace t) ≤ m := by
  obtain ⟨S,hf,hs,h⟩ := h
  letI := hf.fintype
  let E := Module.End.eigenspace (induced hd' T).dualMap t
  let r : E →ₗ[ℂ] (↥S → ℂ) :=
    { toFun := fun f s ↦ f.val (product hd s.val.1 s.val.2.1 s.val.2.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hr : Function.Injective r := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro f hf
    apply eval_injective hd
    apply h
    intro p hp
    exact congrFun hf ⟨p,hp⟩
  rw [← dual_dimension,← LinearMap.finrank_range_of_inj hr]
  apply (LinearMap.range r).finrank_le.trans
  rwa [Module.finrank_pi,← Nat.card_eq_fintype_card,Set.Nat.card_coe_set_eq]

end FiniteHilbert.Terminal.Cubic
