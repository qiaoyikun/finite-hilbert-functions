import FiniteHilbert.ScalarProducts
import FiniteHilbert.CubicArcs

/-! Evaluating the cubic on the radical, or with two entries in the annihilator. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.ScalarTail.Three

variable {e m : ℕ} (B : Frame e 3 m) (c : Coeff)

theorem v000 (he : 3 ≤ e) :
    tri (law B c) (P B 1) (P B 1) (P B 1) = P B 3 := by
  rw [← W_zero B c 1,
    tri_word B c (by decide) he (by decide) (by decide) (by decide),W_zero]

theorem v001 (he : 3 ≤ e) :
    tri (law B c) (P B 1) (P B 1) (Y B) = c 1 • P B e := by
  rw [← W_zero B c 1,← W_y B c (by decide),
    tri_word B c (by decide) he (by decide) (by decide) (by decide),
    W_edge B c (by decide) (by decide)]

theorem v010 (he : 3 ≤ e) :
    tri (law B c) (P B 1) (Y B) (P B 1) = c 1 • P B e := by
  rw [← W_zero B c 1,← W_y B c (by decide),
    tri_word B c (by decide) he (by decide) (by decide) (by decide),
    W_edge B c (by decide) (by decide)]

theorem v011 (he : 3 ≤ e) :
    tri (law B c) (P B 1) (Y B) (Y B) = c 2 • P B e := by
  rw [← W_zero B c 1,← W_y B c (by decide),
    tri_word B c (by decide) he (by decide) (by decide) (by decide),
    W_edge B c (by decide) (by decide)]

theorem v100 (he : 3 ≤ e) :
    tri (law B c) (Y B) (P B 1) (P B 1) = c 1 • P B e := by
  rw [← W_zero B c 1,← W_y B c (by decide),
    tri_word B c (by decide) he (by decide) (by decide) (by decide),
    W_edge B c (by decide) (by decide)]

theorem v101 (he : 3 ≤ e) :
    tri (law B c) (Y B) (P B 1) (Y B) = c 2 • P B e := by
  rw [← W_zero B c 1,← W_y B c (by decide),
    tri_word B c (by decide) he (by decide) (by decide) (by decide),
    W_edge B c (by decide) (by decide)]

theorem v110 (he : 3 ≤ e) :
    tri (law B c) (Y B) (Y B) (P B 1) = c 2 • P B e := by
  rw [← W_zero B c 1,← W_y B c (by decide),
    tri_word B c (by decide) he (by decide) (by decide) (by decide),
    W_edge B c (by decide) (by decide)]

theorem v111 (he : 3 ≤ e) :
    tri (law B c) (Y B) (Y B) (Y B) = c 3 • P B e := by
  rw [← W_y B c (by decide),
    tri_word B c (by decide) he (by decide) (by decide) (by decide),
    W_edge B c (by decide) (by decide)]

theorem mixed (he : 3 < e) {u : Vec m} (hu : u ∈ K B) (w : Vec m) :
    ∃ r a b : ℂ, tri (law B c) u u w = (r^2*(a*c 2+b*c 3)) • P B e := by
  obtain ⟨r,hr⟩ := front_K B he hu
  obtain ⟨a,b,hw⟩ := front_decomp B w
  refine ⟨r,a,b,?_⟩
  rw [tri_front B c rfl he.le hu hu,hr,hw]
  simp only [tri,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  have h1 := v110 B c he.le
  have h2 := v111 B c he.le
  unfold tri at h1 h2
  rw [h1,h2]
  simp only [smul_smul,← add_smul]
  congr 1
  ring

theorem cube (he : 3 < e) {u : Vec m} (hu : u ∈ K B) :
    ∃ r : ℂ, tri (law B c) u u u = (r^3*c 3) • P B e := by
  obtain ⟨r,hr⟩ := front_K B he hu
  refine ⟨r,?_⟩
  rw [tri_front B c rfl he.le hu hu,hr]
  simp only [tri,map_smul,LinearMap.smul_apply]
  have h := v111 B c he.le
  unfold tri at h
  rw [h]
  simp only [smul_smul,← add_smul]
  congr 1
  ring

theorem evaluation (B : Frame 3 3 m) {u v w : Vec m} {a b r s t z : ℂ}
    (hu : front B u = a • P B 1 + b • Y B)
    (hv : front B v = r • P B 1 + s • Y B)
    (hw : front B w = t • P B 1 + z • Y B) :
    tri (law B c) u v w =
      (a*r*t + (a*r*z+a*s*t+b*r*t)*c 1 + (a*s*z+b*r*z+b*s*t)*c 2 + b*s*z*c 3) • P B 3 := by
  rw [tri_front B c rfl le_rfl (K_all B le_rfl u) (K_all B le_rfl v),hu,hv,hw]
  simp only [tri,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  have h000 := v000 B c le_rfl
  have h001 := v001 B c le_rfl
  have h010 := v010 B c le_rfl
  have h011 := v011 B c le_rfl
  have h100 := v100 B c le_rfl
  have h101 := v101 B c le_rfl
  have h110 := v110 B c le_rfl
  have h111 := v111 B c le_rfl
  unfold tri at h000 h001 h010 h011 h100 h101 h110 h111
  rw [h000,h001,h010,h011,h100,h101,h110,h111]
  simp only [smul_smul,← add_smul]
  congr 1
  ring

end FiniteHilbert.ScalarTail.Three
