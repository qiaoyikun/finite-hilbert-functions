import FiniteHilbert.DeterminantInput
import FiniteHilbert.PencilQuarticValue

/-! The determinant classifier detects the singular locus and gives the exact quartic class. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

variable {A B : Gram ℚ} {a : Classes [1,4,2]} {l : TerminalQuartic.Label}

theorem zero_top (h : (detInput A B).classify = none) : top (complexify A B) = 0 := by
  have he := TerminalQuartic.Input.classify_none.mp h
  have ht : Function.Injective (fun i : Fin 4 ↦ (i.val : ℂ)) :=
    fun i j h ↦ Fin.ext (Nat.cast_injective (R := ℂ) h)
  apply probe_zero ht (mem (complexify A B) (basisVector (d := 4)) basisVector)
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change top (complexify A B) (point 0 1) = 0
    rw [det_input_head,he]
    rfl
  change top (complexify A B) (point 1 (j.val : ℂ)) = 0
  rw [top_det,det_input_eval,he]
  change 0+4*(j.val : ℂ)*0+6*(j.val : ℂ)^2*0+4*(j.val : ℂ)^3*0+(j.val : ℂ)^4*0 = 0
  ring

theorem det_some (ha : law (complexify A B) ∈ orbit a)
    (h : (detInput A B).classify = some l) : HasDet a l.vertex := by
  have hn : (detInput A B).cast ≠ 0 := fun e ↦ by
    rw [TerminalQuartic.Input.classify_none.mpr e] at h
    contradiction
  obtain ⟨v,hv,he⟩ := determinant_value ha hn (one_ne_zero : (1 : ℂ) ≠ 0)
    (fun t ↦ by rw [one_mul,det_input_eval])
  obtain rfl := TerminalQuartic.diagram.injective ((TerminalQuartic.Input.class_iff h).mp he)
  exact hv

theorem det_none (ha : law (complexify A B) ∈ orbit a) :
    (detInput A B).classify = none ↔ a ∈ SingularPencil.locus 4 := by
  constructor
  · intro h
    rw [SingularPencil.in_locus ha,SingularPencil.singular_iff]
    intro z
    apply (SingularPencil.read_det z).mp
    rw [← top_eq,zero_top h]
    rfl
  intro hs
  cases h : (detInput A B).classify with
  | none => rfl
  | some l => exact ((det_some ha h).regular hs).elim

end FiniteHilbert.Segre.Four.Probe
