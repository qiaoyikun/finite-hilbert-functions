import FiniteHilbert.ScalarProducts
import FiniteHilbert.QuarticArcs

/-!
# Closed tests for F6

Evaluate the law on two copies of a moving element of Ann(m⁴) and
two arbitrary arguments. The resulting binary quadratic gives both a
determinantal test and a vanishing test. The fourth power of the moving
element distinguishes the two incomparable types.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.ScalarTail.Four

variable {m e : ℕ} (B : Frame e 4 m) (c : Coeff)

theorem y2xx (he : 4 ≤ e) :
    quad (law B c) (Y B) (Y B) (P B 1) (P B 1) = c 2 • P B e := by
  rw [← W_zero B c 1,← W_y B c (by decide),
    quad_word B c (by decide) he (by decide) (by decide) (by decide) (by decide),
    W_edge B c (by decide) (by decide)]

theorem y2xy (he : 4 ≤ e) :
    quad (law B c) (Y B) (Y B) (P B 1) (Y B) = c 3 • P B e := by
  rw [← W_zero B c 1,← W_y B c (by decide),
    quad_word B c (by decide) he (by decide) (by decide) (by decide) (by decide),
    W_edge B c (by decide) (by decide)]

theorem y2yx (he : 4 ≤ e) :
    quad (law B c) (Y B) (Y B) (Y B) (P B 1) = c 3 • P B e := by
  rw [quad,comm B c (Y B) (P B 1)]
  exact y2xy B c he

theorem y4 (he : 4 ≤ e) :
    quad (law B c) (Y B) (Y B) (Y B) (Y B) = c 4 • P B e := by
  rw [← W_y B c (by decide),
    quad_word B c (by decide) he (by decide) (by decide) (by decide) (by decide),
    W_edge B c (by decide) (by decide)]

theorem fourth (he : 4 < e) {u : Vec m} (hu : u ∈ K B) :
    ∃ r : ℂ, quad (law B c) u u u u = (r^4*c 4) • P B e := by
  obtain ⟨r,hr⟩ := front_K B he hu
  refine ⟨r,?_⟩
  rw [quad_front B c rfl he.le hu hu,hr]
  simp only [quad,map_smul,LinearMap.smul_apply]
  have h := y4 B c he.le
  unfold quad at h
  rw [h]
  simp only [smul_smul]
  congr 1
  ring

theorem evaluation (he : 4 < e) {u v w : Vec m} {r a b p q : ℂ}
    (hu : u ∈ K B) (hr : front B u = r • Y B)
    (hv : front B v = a • P B 1 + b • Y B)
    (hw : front B w = p • P B 1 + q • Y B) :
    quad (law B c) u u v w =
      (r^2*(a*p*c 2 + (a*q+b*p)*c 3 + b*q*c 4)) • P B e := by
  rw [quad_front B c rfl he.le hu hu,hr,hv,hw]
  simp only [quad,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  have h1 := y2xx B c he.le
  have h2 := y2xy B c he.le
  have h3 := y2yx B c he.le
  have h4 := y4 B c he.le
  unfold quad at h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  simp only [smul_smul,← add_smul]
  congr 1
  ring

variable {B c} {f : Coeff} {β γ : Law m} {g : Vec m ≃ₗ[ℂ] Vec m}

theorem map_quad (h : ∀ u v, g (β u v) = γ (g u) (g v)) (u v w z : Vec m) :
    g (quad β u v w z) = quad γ (g u) (g v) (g w) (g z) := by rw [quad,quad,h,h,h]

theorem test_last (he : 4 < e) (h : Degenerates (law B c) (law B f))
    (hc : c 4 = 0) : f 4 = 0 := by
  obtain ⟨F,hF,hf,hL⟩ := lift B c f (by decide) he.le
  have ht : quad (law B f) (Y B) (Y B) (Y B) (Y B) = 0 := by
    rw [← hf]
    apply h.vanish ((hF.mul hF).mul (hF.mul hF))
    rintro z ⟨g,hg⟩
    obtain ⟨u,hu,hu'⟩ := hL _ g hg
    obtain ⟨r,hr⟩ := fourth B c he hu
    change quad z (F z) (F z) (F z) (F z) = 0
    rw [← hu',← map_quad hg,hr,hc,mul_zero,zero_smul,map_zero]
  rw [y4 _ _ he.le] at ht
  exact (smul_eq_zero.mp ht).resolve_right (P_ne B (by omega))

theorem test_first (he : 4 < e) (h : Degenerates (law B c) (law B f))
    (hc : c 2 = 0) (hc' : c 3 = 0) (hc'' : c 4 = 0) : f 2 = 0 := by
  obtain ⟨F,hF,hf,hL⟩ := lift B c f (by decide) he.le
  have hP := PolyVector.const (P B 1)
  have ht : quad (law B f) (Y B) (Y B) (P B 1) (P B 1) = 0 := by
    rw [← hf]
    apply h.vanish ((hF.mul hF).mul (hP.mul hP))
    rintro z ⟨g,hg⟩
    obtain ⟨u,hu,hu'⟩ := hL _ g hg
    obtain ⟨v,hv⟩ := g.surjective (P B 1)
    obtain ⟨r,hr⟩ := front_K B he hu
    obtain ⟨a,b,hv'⟩ := front_decomp B v
    change quad z (F z) (F z) (P B 1) (P B 1) = 0
    rw [← hu',← hv,← map_quad hg,evaluation B c he hu hr hv' hv']
    simp [hc,hc',hc'']
  rw [y2xx _ _ he.le] at ht
  exact (smul_eq_zero.mp ht).resolve_right (P_ne B (by omega))

theorem test_det (he : 4 < e) (h : Degenerates (law B c) (law B f))
    (hc : c 2*c 4 = c 3^2) : f 2*f 4 = f 3^2 := by
  obtain ⟨F,hF,hf,hL⟩ := lift B c f (by decide) he.le
  have hP := PolyVector.const (P B 1)
  have hY := PolyVector.const (Y B)
  obtain ⟨i,hi⟩ : ∃ i, P B e i ≠ 0 :=
    Function.ne_iff.mp (P_ne B (by omega))
  let L (v w : Vec m) (z : Law m) := quad z (F z) (F z) v w i
  have ht : L (P B 1) (P B 1) (law B f) * L (Y B) (Y B) (law B f) -
      L (P B 1) (Y B) (law B f) ^ 2 = 0 := by
    refine h.zero (p := fun z ↦ L (P B 1) (P B 1) z * L (Y B) (Y B) z -
      L (P B 1) (Y B) z ^ 2) ?_ ?_
    · exact ((((hF.mul hF).mul (hP.mul hP)) i).mul (((hF.mul hF).mul (hY.mul hY)) i)).sub
        ((((hF.mul hF).mul (hP.mul hY)) i).pow 2)
    rintro z ⟨g,hg⟩
    obtain ⟨u,hu,hu'⟩ := hL _ g hg
    obtain ⟨v,hv⟩ := g.surjective (P B 1)
    obtain ⟨w,hw⟩ := g.surjective (Y B)
    obtain ⟨r,hr⟩ := front_K B he hu
    obtain ⟨a,b,hv'⟩ := front_decomp B v
    obtain ⟨p,q,hw'⟩ := front_decomp B w
    dsimp only [L]
    rw [← hu',← hv,← hw,← map_quad hg,← map_quad hg,← map_quad hg,
      evaluation B c he hu hr hv' hv',evaluation B c he hu hr hw' hw',
      evaluation B c he hu hr hv' hw']
    simp only [map_smul,Pi.smul_apply,smul_eq_mul]
    linear_combination r^4*(a*q-b*p)^2*(g (P B e) i)^2*hc
  simp only [L,hf,y2xx B f he.le,y4 B f he.le,y2xy B f he.le,Pi.smul_apply,smul_eq_mul] at ht
  apply mul_right_cancel₀ (pow_ne_zero 2 hi)
  linear_combination ht

end FiniteHilbert.ScalarTail.Four
