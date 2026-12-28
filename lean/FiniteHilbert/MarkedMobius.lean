import FiniteHilbert.MarkedPolynomial
import FiniteHilbert.RootMatchTest

/-! Fixing one mark reduces projective matching to affine matching. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms.Marked

variable {d : ℕ} {u v : Vec d} {a b : ℂ} {p q : ℂ[X]}

theorem affine_at {A B C D : ℂ} (hn : D*A ≠ B*C)
    (he : ∀ j, B+u j*A = v j*(D+u j*C)) (ha : B+a*A = b*(D+a*C)) :
    LongScalar.Affine (polynomial v b) (polynomial u a) := by
  have h₀ := denominator_ne hn ha
  have hm (j) := denominator_ne hn (he j)
  have hw : A-b*C ≠ 0 := by
    intro hz
    apply hn
    linear_combination (D + a*C) * hz - C * ha
  refine ⟨C/(D+a*C),(A-b*C)/(D+a*C),∏ j, (D+u j*C)/(D+a*C),
    div_ne_zero hw h₀,Finset.prod_ne_zero_iff.mpr (fun j _ ↦ div_ne_zero (hm j) h₀),?_⟩
  intro z
  rw [value,value,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  field_simp [h₀]
  linear_combination z * he j - z * ha

theorem projective (h : v ∈ images u) (i : Fin d) :
    LongScalar.Affine (polynomial v (v i)) (polynomial u (u i)) := by
  obtain ⟨A,B,C,D,hn,he⟩ := (descent (RingHom.id ℂ) u v).mp h
  exact affine_at hn he (he i)

theorem permute (u : Vec d) (σ : Equiv.Perm (Fin d)) (a : ℂ) :
    polynomial (u ∘ σ) a = polynomial u a :=
  Equiv.prod_comp σ fun i ↦ 1 + C (u i-a) * X

end FiniteHilbert.BinaryForms.Marked
