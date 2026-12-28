import FiniteHilbert.RootContraction

/-! A single homography collapses all roots except the chosen one. -/
noncomputable section
open HilbertModality Filter
namespace FiniteHilbert.BinaryForms

open scoped Classical Topology
variable {n : ℕ} {u v : Vec n} {a b c : ℂ}

def exception (a b c x : ℂ) := if x = a then b else c

def collapse (u : Vec n) (a b c t : ℂ) : Vec n :=
  fun i ↦ if u i = a then b else (b*t+c*(u i-a))/(t+(u i-a))

theorem collapse_zero (u : Vec n) (a b c : ℂ) :
    collapse u a b c 0 = exception a b c ∘ u := by
  funext i
  by_cases h : u i = a
  · simp [collapse,exception,h]
  simp [collapse,exception,h,mul_div_cancel_right₀ _ (sub_ne_zero.mpr h)]

theorem collapse_continuous (u : Vec n) (a b c : ℂ) : ContinuousAt (collapse u a b c) 0 := by
  refine continuousAt_pi.mpr fun i ↦ ?_
  by_cases h : u i = a
  · simpa only [collapse,if_pos h] using
      (continuousAt_const : ContinuousAt (fun _ : ℂ ↦ b) 0)
  simp only [collapse,if_neg h]
  exact ((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
    (continuousAt_id.add continuousAt_const) (by simpa using sub_ne_zero.mpr h)

theorem collapse_image {t : ℂ} (hn : b ≠ c) (ht : t ≠ 0) (he : ∀ i, t+(u i-a) ≠ 0) :
    collapse u a b c t ∈ images u := by
  refine (descent (RingHom.id ℂ) u (collapse u a b c t)).mpr ⟨c,b*t-c*a,1,t-a,?_,fun i ↦ ?_⟩
  · apply sub_ne_zero.mp
    rw [show (t-a)*c-(b*t-c*a)*1 = t*(c-b) by ring]
    exact mul_ne_zero ht (sub_ne_zero.mpr hn.symm)
  rw [show t-a + u i*1 = t+(u i-a) by ring,collapse]
  split
  · rename_i h
    rw [h]
    ring
  rw [div_mul_cancel₀ _ (he i)]
  ring

end FiniteHilbert.BinaryForms
