import FiniteHilbert.MinorSamples
import FiniteHilbert.FractionFreeRank

/-! A finite array of evaluations suffices to determine the projective minor width. -/
open HilbertModality Module
namespace FiniteHilbert.SymSq.Minors

variable {n r k : ℕ} {R : Type*} [CommRing R] [DecidableEq R]

def indices (r : ℕ) := (List.finRange r).product (List.finRange r)

def measure (f : Fin r × Fin r → Fin (k+1) → R) := ColumnRank.count ((indices r).map f)

theorem measure_eq (φ : R →+* ℂ) (hi : Function.Injective φ)
    {A : Projection n 2} {J : Fin r → Fin k → Fin n} (hj : Complete J)
    {t : Fin k → ℂ} (ht : Function.Injective t)
    (f : Fin r × Fin r → Fin (k+1) → R)
    (hf : ∀ p i, φ (f p i) = probe t (coord A J p) i) :
    measure f = width A k := by
  have he : ColumnRank.extend φ ∘ f = probe t ∘ coord A J := by
    funext p i
    exact hf p i
  rw [measure,hj.width_eq ht,ColumnRank.columns _ (by simp [indices]) φ hi,he]

theorem exists_nonzero {A : Projection n 2} {J : Fin r → Fin k → Fin n}
    (hj : Complete J) (h : width A k ≠ 0) :
    ∃ p, coord A J p ≠ 0 := by
  by_contra! he
  have hb : system A k = ⊥ := by
    rw [hj.span,eq_bot_iff,Submodule.span_le]
    rintro _ ⟨p,rfl⟩
    rw [he p]
    exact Submodule.zero_mem _
  exact h (by rw [width,hb,finrank_bot])

end FiniteHilbert.SymSq.Minors
