import FiniteHilbert.ProfileSupport

/-! Remove exactly one fiber of a block record. -/
noncomputable section
open scoped Classical
namespace FiniteHilbert.Segre.LocalTest

variable {K : Type*} {P : Blocks K} {t z : K}

def rest (P : Blocks K) (t : K) := P.filter fun x ↦ x.1 ≠ t

theorem rest_valid (hp : valid P) (t : K) : valid (rest P t) :=
  fun x hx ↦ hp x (List.mem_filter.mp hx).1

theorem rest_size (P : Blocks K) (t : K) : total P t + size (rest P t) = size P := by
  induction P with
  | nil => simp [total,rest]
  | cons x P ih =>
    obtain ⟨a,i⟩ := x
    rw [size_cons,total_cons]
    by_cases he : a = t
    · simp [rest,he] at *
      omega
    simp [rest,he] at *
    omega

theorem rest_zero (P : Blocks K) (t : K) (j : ℕ) : profile (rest P t) t j = 0 := by
  apply profile_off
  simp [rootsOf,rest]

theorem rest_other (P : Blocks K) (hz : z ≠ t) (j : ℕ) :
    profile (rest P t) z j = profile P z j := by
  induction P with
  | nil => simp [rest]
  | cons x P ih =>
    obtain ⟨a,i⟩ := x
    by_cases he : a = t
    · subst a
      simpa [rest,Ne.symm hz] using ih
    simp [rest,he] at *
    exact ih

end FiniteHilbert.Segre.LocalTest
