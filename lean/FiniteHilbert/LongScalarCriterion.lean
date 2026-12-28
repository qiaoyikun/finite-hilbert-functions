import FiniteHilbert.LongScalarLift
import FiniteHilbert.LongScalarAffine

/-! A complete isomorphism test for the long scalar tail. -/
noncomputable section
open HilbertModality Module FiniteHilbert.ScalarTail
open HilbertModality.Binary (Gen)
namespace FiniteHilbert.LongScalar

variable {d e : ℕ}
variable {A : LocalModel} {x y X Y : A.carrier} {s t : Coeff}

theorem replace_rows (ht : Presented A x y e d (rows t))
    (he : encode (d-2) t = encode (d-2) s) : Presented A x y e d (rows s) := by
  refine ⟨ht.gen,ht.nil,fun p q hq hp ↦ ?_⟩
  rw [ht.top _ _ hq hp,rows,rows,encode_inj he (by omega : q-2 ≤ d-2)]

theorem point_eq_of_affine (hd : 2 ≤ d) (hl : d < e)
    (he : Affine (encode (d-2) s) (encode (d-2) t)) : point hd hl.le s = point hd hl.le t := by
  obtain ⟨τ,w,c,hw,hc,hf⟩ := he
  obtain ⟨a,hpow⟩ := IsAlgClosed.exists_pow_nat_eq (c*w^2) (by omega : 0 < e-d)
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega : e-d ≠ 0)] at hpow
    exact mul_ne_zero hc (pow_ne_zero _ hw) hpow.symm
  let b := point hd hl.le t
  obtain ⟨x,y,ht⟩ := (point_iff hd hl.le (a := b)).mp rfl
  have h := adapted_of_presented hd hl b.out.property ht
  obtain ⟨X,Y,g,hu,hv,hX⟩ := lift_change hd hl b.out.property ht ha hw τ
  obtain ⟨r,hr⟩ := g.present
  refine ((point_iff hd hl.le (a := b)).mpr ⟨X,Y,replace_rows hr ?_⟩).symm
  apply Polynomial.funext
  intro z
  apply smul_left_injective ℂ h.chain.nonzero
  change (encode (d-2) r).eval z • x^e = (encode (d-2) s).eval z • x^e
  have hp := product_formula hd h ht g hu hv z
  rw [read_polynomial hd hr,hX,smul_smul,hf] at hp
  have he := smul_left_injective ℂ h.chain.nonzero hp
  congr 1
  apply mul_right_cancel₀ (pow_ne_zero e ha)
  rw [he,show a^e = a^d*a^(e-d) by rw [← pow_add,Nat.add_sub_of_le hl.le],hpow]
  ring

theorem point_iff_affine (hd : 2 ≤ d) (hl : d < e) :
    point hd hl.le s = point hd hl.le t ↔ Affine (encode (d-2) s) (encode (d-2) t) :=
  ⟨affine_of_point_eq hd hl,point_eq_of_affine hd hl⟩


/-- Only the first d−1 coefficients are used. The orbit test requires both degree bounds. -/
def atPolynomial (hd : 2 ≤ d) (he : d ≤ e) (p : Polynomial ℂ) : Classes (hilbert d e) :=
  point hd he (decode (d-2) p)

theorem at_encode (hd : 2 ≤ d) (he : d ≤ e) (t : Coeff) :
    atPolynomial hd he (encode (d-2) t) = point hd he t := by
  obtain ⟨x,y,ht⟩ := (point_iff hd he (a := point hd he t)).mp rfl
  exact ((point_iff hd he).mpr ⟨x,y,replace_rows ht
    (encode_decode (encode_degree _ _)).symm⟩).symm

theorem represented (hd : 2 ≤ d) (he : d ≤ e) (a : Classes (hilbert d e)) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ d-2 ∧ atPolynomial hd he p = a := by
  obtain ⟨t,rfl⟩ := onto hd he a
  exact ⟨_,encode_degree _ t,at_encode hd he t⟩

theorem atPolynomial_eq (hd : 2 ≤ d) (hl : d < e) {p q : Polynomial ℂ}
    (hp : p.natDegree ≤ d-2) (hq : q.natDegree ≤ d-2) :
    atPolynomial hd hl.le p = atPolynomial hd hl.le q ↔ Affine p q := by
  rw [atPolynomial,atPolynomial,point_iff_affine hd hl,encode_decode hp,encode_decode hq]

end FiniteHilbert.LongScalar
