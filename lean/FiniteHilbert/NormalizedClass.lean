import FiniteHilbert.FourNormalization
import FiniteHilbert.SegreParameter

/-! The companion's finite diagonal chart exhausts the simple classes without extending the splitting field. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}
variable {x y : ℂ} {s : Vec 4} {t : Parameter}

theorem chart_match (ι : K →+* ℂ) (hu : Function.Injective u) :
    ∃ l, Good l ∧ Match (singles (ι ∘ u)) (singles (slopes (ι l))) := by
  obtain ⟨l,σ,hl,_,hm⟩ := normalize_finite hu
  have hv : ι ∘ slopes l = slopes (ι l) := by
    funext i
    fin_cases i <;> simp [slopes,← one_add_one_eq_two]
  obtain ⟨A,B,C,D,h,e⟩ := hm
  have hp : Mobius u (slopes l ∘ σ.symm) := by
    refine ⟨A,B,C,D,h,fun i ↦ ?_⟩
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using e (σ.symm i)
  refine ⟨l,hl,match_of_roots ⟨σ.symm,?_⟩⟩
  rw [← hv]
  exact hp.lift ι

theorem simple_normal (hs : Function.Injective s) :
    ∃ (l : ℂ) (hl : Good l), simple hs = simple (good_iff.mp hl) := by
  obtain ⟨l,hl,h⟩ := chart_match (RingHom.id ℂ) hs
  exact ⟨l,hl,((simple_represents hs).eq_iff (simple_represents _)).mpr h⟩

theorem generic_normal (t : Parameter) :
    ∃ (l : ℂ) (hl : Good l), simple (good_iff.mp hl) = generic t := by
  obtain ⟨l,hl,h⟩ := simple_normal (roots_of_parameter t).choose_spec.1
  exact ⟨l,hl,h.symm⟩

end FiniteHilbert.Segre.Four.Chart
