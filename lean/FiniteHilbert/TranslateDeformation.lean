import FiniteHilbert.RatioDeformation

/-! Shift the source and target by the same scalar. -/
noncomputable section
open HilbertModality Module LinearMap Filter FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.Operator
namespace FiniteHilbert.Segre.Deformation

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {n : ℕ} {A : Projection n 2} {L M : Blocks ℂ}
variable {T : End ℂ U} {S : End ℂ V} {R : End ℂ W}

def Pair.translate (P : Pair V) (a : ℂ) : Pair V where
  base := P.base
  next := P.next + a • P.base
  base_swap := P.base_swap
  next_swap x y := by
    simp only [LinearMap.add_apply,LinearMap.smul_apply,P.base_swap x y,P.next_swap x y]

theorem Presents.translate {P : Pair V} (h : Presents T P.base P.next) (a : ℂ) :
    Presents (T+a • 1) (P.translate a).base (P.translate a).next := by
  obtain ⟨F,f,hf,hg⟩ := h
  refine ⟨F,f,hf,fun x y ↦ ?_⟩
  simp [Pair.translate,hf,hg]

theorem Deforms.translate (h : Deforms T S) (a : ℂ) : Deforms (T+a • 1) (S+a • 1) := by
  obtain ⟨P,hp,hi,h0,ht⟩ := h
  refine ⟨fun t ↦ (P t).translate a,⟨hp.1,?_⟩,hi,h0.translate a,
    fun t hn ↦ (ht t hn).translate a⟩
  intro x y
  exact (hp.2 x y).add ((ScalarCurve.const a).mul (hp.1 x y))

end FiniteHilbert.Segre.Deformation
