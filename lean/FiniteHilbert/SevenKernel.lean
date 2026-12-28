import FiniteHilbert.SevenPowers
import FiniteHilbert.Projection

/-! The third-power kernel detects whether the extra cubic is a socle vector. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Seven
open Spine

variable {e m : ℕ} (B : BasisAt e m) {D E : Data}

theorem kernel_three (he : 5 ≤ e) (hD : Valid D) :
    LinearMap.ker (law B D (PowerTest (P B 1) 2 (law B D))) = K B 3 := by
  rw [(tail B D he hD).powerTest]
  exact kernel_of_shift B _ (by decide) (fun _ _ ↦ mul_P B D he) (side B D he (by decide))

theorem R_zero (hd : D.d = 0) : law B D (R B) = 0 := by
  apply B.ext
  intro i
  simp [law_R,timesR,hd]

theorem annihilate (he : 5 ≤ e) (hD : Valid D) (hd : D.d = 0) :
    ∀ v ∈ powerFromOne (law B D) 2, K B 3 ≤ LinearMap.ker (law B D v) := by
  intro v hv y hy
  rw [LinearMap.mem_ker,comm]
  suffices powerFromOne (law B D) 2 ≤ LinearMap.ker (law B D y) from this hv
  rw [powers B D he hD,Words.layer,Submodule.span_le]
  rintro _ ⟨i|i,hi,rfl⟩
  · change 2 ≤ wt (e := e) (.inl i) at hi
    simp only [wt,size,xp,yp] at hi
    rw [SetLike.mem_coe,LinearMap.mem_ker,comm,← P_basis]
    suffices K B 3 ≤ LinearMap.ker (law B D (P B (i.val+1))) from this hy
    apply K_le
    · intro j hj _ h
      rw [LinearMap.mem_ker,mul_P B D he (by omega) hj,P_stop B (by omega)]
    exact side B D he (by omega)
  change 2 ≤ wt (e := e) (.inr i) at hi
  cases i <;> simp [wt,size,xp,yp] at hi
  change law B D y (R B) = 0
  rw [comm,R_zero B hd,LinearMap.zero_apply]

theorem lift3 (he : 5 ≤ e) (hD : Valid D) (hE : Valid E) (hd : D.d = 0) :
    ∃ f : Law m → Vec m, PolyVector f ∧ f (law B E) = Y B ∧
      ∀ z (g : Vec m ≃ₗ[ℂ] Vec m), (∀ a b, g (law B D a b) = z (g a) (g b)) →
        ∃ v ∈ K B 3, g v = f z :=
  lift_vector _ _ _ _ _ (annihilate B he hD hd) (kernel_three B he hE) (K_mem B 3 .y)

theorem socle (he : 5 ≤ e) (hD : Valid D) (hE : Valid E)
    (h : Degenerates (law B D) (law B E)) (hd : D.d = 0) : E.d = 0 := by
  obtain ⟨f,hf,hf',hl⟩ := lift3 B he hD hE hd
  have hr : R B ∈ powerFromOne (law B E) 2 := by
    rw [powers B E he hE]
    exact Words.word_mem _ _ _ le_rfl
  obtain ⟨r,hr,hr',hm⟩ := Projects.extend_vector hr
  have hz : law B E (r (law B E)) (f (law B E)) = 0 := by
    apply h.vanish (PolyVector.mul (u := r) hr hf)
    rintro z ⟨g,hg⟩
    obtain ⟨v,hv,hv'⟩ := hl z g hg
    have hu := hm z
    rw [map_powers hg] at hu
    obtain ⟨u,hu,hu'⟩ := hu
    change g u = r z at hu'
    have he' : law B D u v = 0 := annihilate B he hD hd u hu hv
    rw [← hv',← hu',← hg,he',map_zero]
  rw [hf',hr',Y,law_R] at hz
  exact (smul_eq_zero.mp (show E.d • P B e = 0 from hz)).resolve_right (P_ne _ (by omega))

end FiniteHilbert.Seven
