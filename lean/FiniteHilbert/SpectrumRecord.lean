import FiniteHilbert.ThinForms
import FiniteHilbert.OperatorLift

/-!
# Recording an endomorphism once the eigenvalues are fixed

At a step of kernel dimension h the incremental cost 2h(n-h)
saves h². The sum of these savings is at least n.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U W : Submodule ℂ V} {a : ℂ}

open FiniteHilbert.Coordinates

variable {ι : Type} [Fintype ι] (C : Transport V ι)

theorem root_ambient (h : Stable A U) (hr : Root (part h) a) : Root A a := by
  unfold Root at hr ⊢
  rw [shifted_nullity] at hr
  exact hr.trans_le (Submodule.finrank_mono inf_le_right)

theorem fixed_spectrum (h : Stable A U) {Z : Set ℂ} (hz : Z.Finite)
    (hZ : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ Z, σ z = z) → ∀ a, Root A a → σ a = a) :
    ∃ Y : Set ℂ, Y.Finite ∧ Z ⊆ Y ∧ C.records A U Y ∧
      Y.ncard + finrank ℂ U ≤ Z.ncard + (finrank ℂ U)^2 := by
  induction hn : finrank ℂ U using Nat.strong_induction_on generalizing U with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn'
    · refine ⟨Z,hz,Set.Subset.rfl,?_,by simp⟩
      intro σ _ _ x hx
      rw [Submodule.finrank_eq_zero.mp hn,Submodule.mem_bot] at hx
      have he : C.act σ (0 : V) = 0 := by simpa using C.sub σ (0 : V) 0
      rw [hx,map_zero,he,map_zero]
    obtain ⟨a,ha⟩ := root_exists (part h) (by omega)
    have hh := shifted_rank h a
    have ht : 0 < nullity (factor (part h) a) := ha
    have hm : finrank ℂ (U.map (factor A a)) < n := by omega
    obtain ⟨X,hx,hz',hr,hk⟩ := ih _ hm (h.shifted a) rfl
    obtain ⟨Y,hy,hxy,hc,he⟩ := Transport.records.lift C (h.shift a) hr hx
    have hs := hz'.trans hxy
    refine ⟨Y,hy,hs,fun σ hσ hf ↦ he σ hσ hf
      (hZ σ (fun z h ↦ hf z (hs h)) a (root_ambient _ ha)),?_⟩
    let m := finrank ℂ (U.map (factor A a))
    change Y.ncard ≤ X.ncard + 2*m*(finrank ℂ U-m) at hc
    change X.ncard + m ≤ Z.ncard + m^2 at hk
    change m + nullity (factor (part h) a) = finrank ℂ U at hh
    rw [Nat.sub_eq_of_eq_add' hh.symm] at hc
    have he' : n^2 = m^2 + 2*m*nullity (factor (part h) a) +
        nullity (factor (part h) a)^2 := by rw [← add_sq,hh,hn]
    have : nullity (factor (part h) a) ≤ nullity (factor (part h) a)^2 := by nlinarith
    omega

end FiniteHilbert.Terminal.Quadrics
