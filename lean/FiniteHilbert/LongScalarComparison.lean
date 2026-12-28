import FiniteHilbert.LongScalarReading

/-! In the open chart the observed polynomial is an affine transform of the source. -/
noncomputable section
open HilbertModality Module FiniteHilbert.ScalarTail
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}

variable {m : ℕ} {A : LocalModel} {t : Coeff} {B : Frame e d m} {β γ : Law m}

theorem Reader.compare (R : Reader B t) (hd : 2 ≤ d) (hl : d < e)
    (x y : Vec m) (hy : y ∈ K B)
    (hx : PowerTest x (e-1) (law B (rows t)) ≠ 0) :
    ∃ a τ w : ℂ, ∀ z : ℂ, observe (law B (rows t)) x y z (d-2) =
      (a^d*w^2*(encode (d-2) t).eval (τ+w*z)) • P B e := by
  have hp := R.presented hd hl.le
  have h := adapted_of_presented hd hl R.profile hp
  have hk := R.kills hd hl.le hl hy
  obtain ⟨a,b,hu⟩ := linear_part hp.gen (R.mem x)
  obtain ⟨c,hv⟩ := transverse_part hl h (R.mem y) hk
  have hn : a ≠ 0 := by
    intro ha
    apply hx
    apply R.inj
    rw [test_read R.mul,Nat.sub_add_cancel (by omega : 1 ≤ e),
      top_change hd hl hp (R.mem x) hu,ha,zero_pow (by omega : e ≠ 0),zero_smul,map_zero]
  refine ⟨a,b/a,c/a,fun z ↦ ?_⟩
  apply R.inj
  rw [observe_read R.mul,map_smul,R.read_power hd hl.le e (by omega)]
  exact product_of_transverse hd h hp (R.mem x) (R.mem y) hk
    (by rwa [mul_div_cancel₀ _ hn]) (by rwa [mul_div_cancel₀ _ hn]) z

theorem observed_orbit (R : Reader B t) (hd : 2 ≤ d) (hl : d < e)
    (x y : Vec m) (hy : y ∈ K B) (g : Vec m ≃ₗ[ℂ] Vec m)
    (hg : ∀ a b, g (law B (rows t) a b) = β (g a) (g b))
    (i : Fin m) (hx : PowerTest x (e-1) β i ≠ 0) :
    ∃ w τ c : ℂ, ∀ z : ℂ,
      observe β x (g y) z (d-2) i = c*w^2*(encode (d-2) t).eval (τ+w*z) := by
  have ht : PowerTest (g.symm x) (e-1) (law B (rows t)) ≠ 0 := by
    intro hz
    have hh := test_map g hg (g.symm x) (e-1)
    rw [g.apply_symm_apply,hz,map_zero] at hh
    exact hx (congrFun hh.symm i)
  obtain ⟨a,τ,w,h⟩ := R.compare hd hl (g.symm x) y hy ht
  refine ⟨w,τ,a^d*g (P B e) i,fun z ↦ ?_⟩
  have he := observe_map g hg (g.symm x) y z (d-2)
  rw [g.apply_symm_apply,h,map_smul] at he
  rw [← he,Pi.smul_apply,smul_eq_mul]
  ring

end FiniteHilbert.LongScalar
