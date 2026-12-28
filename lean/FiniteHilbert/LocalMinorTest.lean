import FiniteHilbert.MinorPolynomial

/-! Test common vanishing order at an affine point with a weight for each missing row. -/
noncomputable section
open HilbertModality Module Polynomial
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

def localSpace (t : ℂ) (e r : ℕ) : Submodule ℂ (Forms 2) where
  carrier := {F | ∃ p : ℂ[X], (∀ z, eval z p = F (point (t+z) (-1))) ∧
    (X : ℂ[X])^r ∣ Polynomial.X^e * p}
  zero_mem' := ⟨0,by simp,by simp⟩
  add_mem' := by
    rintro F G ⟨p,hp,hd⟩ ⟨q,hq,hf⟩
    exact ⟨p+q,by simp [hp,hq],by rw [mul_add]; exact dvd_add hd hf⟩
  smul_mem' := by
    rintro c F ⟨p,hp,hd⟩
    refine ⟨C c * p,by simp [hp],?_⟩
    rw [mul_left_comm]; exact dvd_mul_of_dvd_right hd _

theorem local_iff {t : ℂ} {e r : ℕ} {p : ℂ[X]} {F : Forms 2}
    (h : ∀ z, eval z p = F (point (t+z) (-1))) :
    F ∈ localSpace t e r ↔ (X : ℂ[X])^r ∣ Polynomial.X^e * p := by
  refine ⟨?_,fun hd ↦ ⟨p,h,hd⟩⟩
  rintro ⟨q,hq,hd⟩
  rwa [Polynomial.funext (p := q) (q := p) fun z ↦ (hq z).trans (h z).symm] at hd

def LocalBound (A : Projection n 2) (t : ℂ) (j r : ℕ) : Prop :=
  ∀ k ≤ n, system A k ≤ localSpace t (j*(n-k)) r

theorem LocalBound.transfer {t : ℂ} {j r : ℕ} (h : LocalBound A t j r)
    (hs : ∀ k ≤ n, system B k ≤ system A k) : LocalBound B t j r :=
  fun k hk ↦ (hs k hk).trans (h k hk)

end FiniteHilbert.SymSq.Minors
