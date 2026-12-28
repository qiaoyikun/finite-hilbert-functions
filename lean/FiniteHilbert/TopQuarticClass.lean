import FiniteHilbert.TopMinorSystem
import FiniteHilbert.MinorLines
import FiniteHilbert.MinorProfile
import FiniteHilbert.PencilQuarticValue
import FiniteHilbert.QuarticSampling

/-! Equal determinant lines yield a common determinant vertex, in any coordinates. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

variable {A B : Projection 4 2} {x y : Classes [1,4,2]}

theorem top_quartic (hn : top A ≠ 0) :
    ∃ q : TerminalQuartic.Q, q ≠ 0 ∧ ∀ s : ℂ, detAt 4 (law A) 1 s = (q.shear s).a := by
  obtain ⟨p,hp⟩ := chart_minor A (basisVector (d := 4)) basisVector
  have he (s : ℂ) : detAt 4 (law A) 1 s = ((binomial p).shear s).a := by
    rw [binomial_eval hp.degree,hp.affine]
    exact (top_det _ _ _).symm
  refine ⟨binomial p,?_,he⟩
  intro hq
  apply hn
  have ht : Function.Injective (fun i : Fin 4 ↦ (i.val : ℂ)) :=
    fun i j h ↦ Fin.ext (Nat.cast_injective (R := ℂ) h)
  apply probe_zero ht (Minors.mem A (basisVector (d := 4)) basisVector)
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact (hp.infinity.symm.trans (congrArg TerminalQuartic.Q.e hq))
  change top A (point 1 (j.val : ℂ)) = 0
  rw [top_det,he,hq]
  change 0+4*(j.val : ℂ)*0+6*(j.val : ℂ)^2*0+4*(j.val : ℂ)^3*0+(j.val : ℂ)^4*0 = 0
  ring

theorem common_quartic (ha : law A ∈ orbit x) (hb : law B ∈ orbit y)
    (hm : Matches A B 4) (hx : x ∉ SingularPencil.locus 4) :
    ∃ v, HasDet x v ∧ HasDet y v := by
  have hn : top A ≠ 0 := mt (top_singular ha).mp hx
  have hw := width_top_one hn
  obtain ⟨T,ht,he⟩ := hm.align hw ha
  have hw' := hm.1.symm.trans hw
  have nt : top T ≠ 0 := mt (top_singular ht).mp hx
  have nb : top B ≠ 0 := fun h ↦ Nat.zero_ne_one ((width_top_zero.mpr h).symm.trans hw')
  have hT : top T ∈ system B 4 := he ▸ Minors.mem T basisVector basisVector
  obtain ⟨s,hs,h⟩ := generator hw' hT nt (show top B ∈ system B 4 from
    Minors.mem B basisVector basisVector) nb
  obtain ⟨q,hq,hv⟩ := top_quartic nt
  obtain ⟨v,hxv,hxq⟩ := determinant_value ht hq (one_ne_zero : (1 : ℂ) ≠ 0)
    (by simpa using hv)
  have hh (t : ℂ) : detAt 4 (law B) 1 t = s * (q.shear t).a := by
    rw [← top_det,← h,Pi.smul_apply,smul_eq_mul,top_det,hv]
  obtain ⟨w,hyw,hyq⟩ := determinant_value hb hq hs hh
  obtain rfl := TerminalQuartic.diagram.injective ((TerminalQuartic.exists_unique hq).unique hxq hyq)
  exact ⟨v,hxv,hyw⟩

end FiniteHilbert.Segre.Four.Probe
