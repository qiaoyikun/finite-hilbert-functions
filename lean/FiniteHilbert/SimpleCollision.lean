import FiniteHilbert.TripleFrames
import FiniteHilbert.ChainLabels
import FiniteHilbert.SegreParameter

/-! Simultaneous polynomial representatives of a projectivity contracting three roots. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Four

open scoped Classical
open ScalarCurve Filter
open BinaryForms

variable {u : Vec 4} {t : ℂ}

def gap (u : Vec 4) (i : Fin 4) (t : ℂ) := t - (u 3 - u i)

def focus (u : Vec 4) (t : ℂ) : Vec 4 :=
  ![t*gap u 1 t*gap u 2 t, t*gap u 0 t*gap u 2 t, t*gap u 0 t*gap u 1 t,
    gap u 0 t*gap u 1 t*gap u 2 t]

theorem fourth_ne {t : ℂ} (h : ∀ i : Fin 4, i ≠ 3 → gap u i t ≠ 0) :
    focus u t 3 ≠ 0 :=
  mul_ne_zero (mul_ne_zero (h 0 (by decide)) (h 1 (by decide))) (h 2 (by decide))

theorem focus_at_zero (hu : Function.Injective u) : focus u 0 3 ≠ 0 := by
  apply fourth_ne
  intro i hi
  simp [gap,sub_eq_zero,hu.eq_iff,hi,Ne.symm hi]

theorem focus_changes (u : Vec 4) : ∀ᶠ t in cofinite, focus u t ∈ images u := by
  have he : ∀ᶠ t in cofinite, ∀ i : Fin 4, gap u i t ≠ 0 :=
    eventually_all.mpr fun i ↦ (eventually_cofinite_ne _).mono fun _ h ↦ sub_ne_zero.mpr h
  filter_upwards [he,eventually_cofinite_ne 0] with t h ht
  have hn := fourth_ne (u := u) (t := t) fun i _ ↦ h i
  refine (descent (RingHom.id ℂ) u (focus u t)).mpr
    ⟨0,t*focus u t 3,1,t-u 3,by simp [ht,hn],?_⟩
  intro i
  fin_cases i <;> simp [focus,gap] <;> ring

def contract (u : Vec 4) (t : ℂ) :=
  tri (focus u t 0) (focus u t 1) (focus u t 2) (focus u t 3)

theorem contract_arc (u : Vec 4) : Arc (contract u) := by
  have hg (i : Fin 4) : ScalarCurve (gap u i) := curve_sub param (const _)
  exact tri_arc ((param.mul (hg 1)).mul (hg 2)) ((param.mul (hg 0)).mul (hg 2))
    ((param.mul (hg 0)).mul (hg 1)) (((hg 0).mul (hg 1)).mul (hg 2))

theorem contract_general (hu : Function.Injective u) (h : focus u t ∈ images u) :
    law (contract u t) ∈ orbit (simple hu) := by
  have hv : Function.Injective (focus u t) := fun _ _ he ↦ hu (images.repeat_eq (images.inverse h) he)
  have hz : Fits (contract u t) (singles (focus u t)) :=
    tri_simple (hv.ne (show (0 : Fin 4) ≠ 1 by decide)) (hv.ne (by decide))
      (hv.ne (by decide)) _
  exact hz.orbit (simple_represents hu) (match_of_roots ⟨Equiv.refl _,images.inverse h⟩)

theorem contract_special (hu : Function.Injective u) :
    law (contract u 0) ∈ orbit (discrete 1) := by
  have h := (tri_chain 0 (focus u 0 3)).row1 (focus_at_zero hu).symm
  simpa [contract,focus] using h

theorem simple_to_one (hu : Function.Injective u) : discrete 1 ≤ simple hu :=
  (contract_arc u).le ((focus_changes u).mono fun _ h ↦ contract_general hu h)
    (contract_special hu)

theorem generic_to_one (s : Parameter) : discrete 1 ≤ generic s :=
  simple_to_one (roots_of_parameter s).choose_spec.1

end FiniteHilbert.Segre.Four
