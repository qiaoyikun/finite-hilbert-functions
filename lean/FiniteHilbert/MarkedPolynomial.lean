import FiniteHilbert.BinaryGeneralForm
import FiniteHilbert.BinaryClass
import FiniteHilbert.LongScalarAffine

/-! Moving a marked point to infinity and retaining the binary algebra. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms.Marked

variable {d : ℕ} {u v : Vec d} {a b : ℂ} {p q : ℂ[X]}

def polynomial (u : Vec d) (a : ℂ) : ℂ[X] :=
  ∏ i, (1 + C (u i - a) * X)

theorem value (u : Vec d) (a z : ℂ) :
    (polynomial u a).eval z = ∏ i, (1 + (u i - a) * z) := by
  simp [polynomial,eval_prod]

theorem nonzero (u : Vec d) (a : ℂ) : polynomial u a ≠ 0 := by
  intro he
  have h := value u a 0
  simp [he] at h

variable {L : HF} {h : Shape (two L) 1} {A B : Classes (two L)}

def Exhibits (h : Shape (two L) 1) (p : ℂ[X]) (A : Classes (two L)) : Prop :=
  ∃ (f : Form L) (hf : f ≠ 0), dehom L f = p ∧ h.point hf = A

theorem Exhibits.unique (ha : Exhibits h p A) (hb : Exhibits h p B) : A = B := by
  obtain ⟨f,hf,rfl,rfl⟩ := ha
  obtain ⟨g,hg,he,rfl⟩ := hb
  cases dehom_injective L he
  rfl

theorem Exhibits.pull (ha : Exhibits h q A) (he : LongScalar.Affine p q) :
    Exhibits h p A := by
  obtain ⟨f,hf,rfl,rfl⟩ := ha
  obtain ⟨t,w,c,hw,hc,hv⟩ := he
  let g := frame ![w,0] ![t,1] (by simpa using hw)
  obtain ⟨m,hm⟩ := realize (H := two L) (SymSq.transpose g)
  have hn : c⁻¹ • action m f ≠ 0 := smul_ne_zero (inv_ne_zero hc)
    ((action m).map_ne_zero_iff.mpr hf)
  refine ⟨_,hn,?_,((h.point_iff hf hn).mpr ⟨m,c,hc,by rw [smul_inv_smul₀ hc]⟩).symm⟩
  apply Polynomial.funext
  intro z
  have eg : g ![z,1] = ![t+w*z,1] := by
    ext i
    fin_cases i <;> simp [g,frame_apply,mul_comm,add_comm]
  rw [map_smul,eval_smul,← coe_aeval_eq_eval,affine_eval,sample_action hm,
    SymSq.transpose_transpose]
  change c⁻¹ • sample (H := two L) (g ![z,1]) f = _
  rw [eg,← affine_eval,coe_aeval_eq_eval,hv,smul_eq_mul,inv_mul_cancel_left₀ hc,coe_aeval_eq_eval]



theorem exhibits (h : Shape (two L) 1) (u : Vec (deg L)) (a : ℂ) :
    Exhibits h (polynomial u a) (algebra h u) := by
  let g := frame ![-a,1] ![1,0] (by simp)
  obtain ⟨m,hm⟩ := realize (H := two L) (SymSq.transpose g)
  have hn : action m (affine L u) ≠ 0 :=
    (action m).map_ne_zero_iff.mpr (affine_ne u)
  refine ⟨_,hn,?_,((h.point_iff (affine_ne u) hn).mpr ⟨m,1,one_ne_zero,(one_smul _ _).symm⟩).symm⟩
  apply Polynomial.funext
  intro z
  rw [value,← coe_aeval_eq_eval,affine_eval,sample_action hm,SymSq.transpose_transpose,affine,
    sample_product]
  apply Finset.prod_congr rfl
  intro i _
  change SymSq.dual 2 (tip (u i)) (g ![z,1]) = _
  simp only [dot_two,g,frame_apply]
  simp
  ring

end FiniteHilbert.BinaryForms.Marked
