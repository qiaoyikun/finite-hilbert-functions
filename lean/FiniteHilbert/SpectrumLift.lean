import FiniteHilbert.SpectrumRecord
import FiniteHilbert.MirrorComponents

/-!
# Extending a matrix record without paying again for the chosen root
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U : Submodule ℂ V} {a b : ℂ}

variable {ι : Type} [Fintype ι] (C : Transport V ι)

theorem lift_pinned (h : Stable A U) {Z : Set ℂ} (hf : Z.Finite) (hp : pinned Z a)
    (hr : C.records A (U.map (factor A a)) Z) :
    ∃ Y : Set ℂ, Y.Finite ∧ Z ⊆ Y ∧ C.records A U Y ∧
      Y.ncard + (finrank ℂ (U.map (factor A a)))^2 +
        (nullity (factor (part h) a))^2 ≤ Z.ncard + (finrank ℂ U)^2 := by
  obtain ⟨Y,hy,hz,hc,he⟩ := Transport.records.lift C (h.shift a) hr hf
  refine ⟨Y,hy,hz,fun σ hu hσ ↦ he σ hu hσ (pinned_mono hp hz σ hσ),?_⟩
  have hh := shifted_rank h a
  let m := finrank ℂ (U.map (factor A a))
  let b := nullity (factor (part h) a)
  change Y.ncard ≤ Z.ncard + 2*m*(finrank ℂ U-m) at hc
  change m + b = finrank ℂ U at hh
  rw [Nat.sub_eq_of_eq_add' hh.symm] at hc
  change Y.ncard + m^2 + b^2 ≤ _
  rw [← hh,add_sq]
  omega

theorem lift_pinned_zero (h : Stable A U) {Z : Set ℂ} (hf : Z.Finite)
    (hr : C.records A (U.map A) Z) :
    ∃ Y : Set ℂ, Y.Finite ∧ Z ⊆ Y ∧ C.records A U Y ∧
      Y.ncard + (finrank ℂ (U.map A))^2 + nullity (part h)^2 ≤
        Z.ncard + (finrank ℂ U)^2 := by
  have he := lift_pinned C h hf (show pinned Z 0 from fun σ _ ↦ map_zero σ)
  rw [show factor A 0 = A by simp [factor],show factor (part h) 0 = part h by simp [factor]] at he
  exact he hr

theorem lift_pinned_pair (h : Stable A U) (ha : a ≠ 0) {Z : Set ℂ} (hf : Z.Finite)
    (hp : pinned Z a) (hr : C.records A ((U.map (factor A a)).map (factor A (-a))) Z) :
    ∃ Y : Set ℂ, Y.Finite ∧ Z ⊆ Y ∧ C.records A U Y ∧
      Y.ncard + (finrank ℂ ((U.map (factor A a)).map (factor A (-a))))^2 +
        (nullity (factor (part h) a))^2 + (nullity (factor (part h) (-a)))^2 ≤
          Z.ncard + (finrank ℂ U)^2 := by
  have hp' : pinned Z (-a) := fun σ hσ ↦ by rw [map_neg,hp σ hσ]
  obtain ⟨X,hx,hz,hr',hk⟩ := lift_pinned C (h.shifted a) hf hp' hr
  obtain ⟨Y,hy,hm,hr'',hc⟩ := lift_pinned C h hx (pinned_mono hp hz) hr'
  refine ⟨Y,hy,hz.trans hm,hr'',?_⟩
  have he := shifted_rank (h.shifted a) (-a)
  rw [Nat.add_left_cancel (he.trans (paired_rank h ha).symm)] at hk
  omega

end FiniteHilbert.Terminal.Quadrics
