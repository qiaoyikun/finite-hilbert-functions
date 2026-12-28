import FiniteHilbert.OperatorRowSpace
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! Roots shared by all columns on a row frame are eigenvalues. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}
variable {k : ℕ} {T : Op K n}

variable {v : Fin k → Fin n → K} {d : Fin k → Cov K n}

theorem DualFrame.spectrum (hd : DualFrame v d) {t : K} {r : ℕ} (hr : 0 < r)
    (h : ∀ l, (X - C t)^r ∣ operatorMinor T v l) :
    T.HasEigenvalue t ∧ r ≤ k := by
  constructor
  · rw [Module.End.hasEigenvalue_iff_mem_spectrum,spectrum.mem_iff]
    intro hu
    obtain ⟨S,hS⟩ := hu.exists_left_inv
    have he (x : Fin n → K) : S (t • x - T x) = x :=
      DFunLike.congr_fun hS x
    let l := fun b ↦ (d b).comp S
    have hz := (dvd_iff_isRoot.mp ((dvd_pow_self _ hr.ne').trans (h l))).eq_zero
    have hi : Matrix.of (fun i b ↦ l b (t • v i - T (v i))) = 1 := by
      ext i b
      simp [l,he,hd i b,Matrix.one_apply]
    rw [eval_operatorMinor,hi,Matrix.det_one] at hz
    exact one_ne_zero hz
  · have hn : operatorMinor T v d ≠ 0 := by
      intro hz
      have ht := hd.top T
      rw [hz,coeff_zero] at ht
      exact zero_ne_one ht
    simpa only [natDegree_pow,natDegree_X_sub_C,mul_one,hd.degree] using
      natDegree_le_of_dvd (h d) hn

end FiniteHilbert.PencilIndex
