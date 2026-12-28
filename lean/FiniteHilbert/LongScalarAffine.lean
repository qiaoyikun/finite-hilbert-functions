import FiniteHilbert.LongScalarErrors
import FiniteHilbert.LongScalarPolynomial

/-! Two transverse factors give the affine invariant of a long scalar tail. -/
noncomputable section
open HilbertModality Module FiniteHilbert.ScalarTail
open HilbertModality.Binary (Gen)
namespace FiniteHilbert.LongScalar

variable {d e : ℕ}
variable {A : LocalModel} {x y X Y : A.carrier} {s t : Coeff}

/-- Equivalence by translation, dilation and a nonzero scalar, including the zero polynomial. -/
def Affine (p q : Polynomial ℂ) : Prop :=
  ∃ τ w c : ℂ, w ≠ 0 ∧ c ≠ 0 ∧ ∀ z, q.eval (τ+w*z) = c*p.eval z

/-- Also valid for a dependent tangent map, as required at an orbit boundary. -/
theorem product_of_transverse (hd : 2 ≤ d) (h : Adapted A x y d e)
    (ht : Presented A x y e d (rows t)) (hX : X ∈ maximal A)
    (hY : Y ∈ maximal A) (hK : Kills A d Y)
    {a τ w : ℂ} (hu : X-(a • x+(a*τ) • y) ∈ maximal A^2)
    (hv : Y-(a*w) • y ∈ maximal A^2) (z : ℂ) :
    Y^2 * (X+z • Y)^(d-2) =
      (a^d*w^2*(encode (d-2) t).eval (τ+w*z)) • x^e := by
  rw [affine_product hd h hX hY hK hu hv z,
    show a*τ+a*w*z=a*(τ+w*z) by ring, ← smul_smul a (τ+w*z), ← smul_add,
    smul_pow,smul_pow,smul_mul_assoc,mul_smul_comm,read_polynomial hd ht,
    smul_smul,smul_smul,mul_pow]
  rw [show a^2*w^2*a^(d-2) = a^d*w^2 by
    rw [mul_right_comm,← pow_add,show 2+(d-2)=d by omega]]


theorem product_formula (hd : 2 ≤ d) (h : Adapted A x y d e)
    (ht : Presented A x y e d (rows t)) (g : Adapted A X Y d e)
    {a τ w : ℂ} (hu : X-(a • x+(a*τ) • y) ∈ maximal A^2)
    (hv : Y-(a*w) • y ∈ maximal A^2) (z : ℂ) :
    Y^2 * (X+z • Y)^(d-2) =
      (a^d*w^2*(encode (d-2) t).eval (τ+w*z)) • x^e :=
  product_of_transverse hd h ht g.gen.left g.gen.right g.kills hu hv z

theorem affine_of_point_eq (hd : 2 ≤ d) (hl : d < e)
    (he : point hd hl.le s = point hd hl.le t) :
    Affine (encode (d-2) s) (encode (d-2) t) := by
  obtain ⟨A,x,y,X,Y,ha,ht,hs⟩ := (common_model hd hl.le).mp he.symm
  have h := adapted_of_presented hd hl ha ht
  have g := adapted_of_presented hd hl ha hs
  obtain ⟨a,b,c,ha,hc,hu,hv,hw⟩ := triangular hd hl ha ht g
  let w := c/a
  have hn : w ≠ 0 := div_ne_zero hc ha
  have hwa : a*w = c := mul_div_cancel₀ _ ha
  refine ⟨b/a,w,a^(e-d)/w^2,hn,div_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hn),fun z ↦ ?_⟩
  have hp := product_formula hd h ht g (a := a) (τ := b/a) (w := w)
    (by rwa [mul_div_cancel₀ _ ha]) (by rwa [hwa]) z
  rw [read_polynomial hd hs,hw,smul_smul] at hp
  have hr := smul_left_injective ℂ h.chain.nonzero hp
  apply mul_left_cancel₀ (show a^d*w^2 ≠ 0 from mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hn))
  rw [← hr,show a^e = a^d * a^(e-d) by rw [← pow_add,Nat.add_sub_of_le hl.le]]
  field_simp
  ring

end FiniteHilbert.LongScalar
