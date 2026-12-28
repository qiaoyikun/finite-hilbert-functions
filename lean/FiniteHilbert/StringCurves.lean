import FiniteHilbert.TwoStrings

/-! Polynomial arcs of tables. A coefficient of y² and the last relation
may vary simultaneously. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert

def ScalarCurve (c : ℂ → ℂ) := ∃ p : Polynomial ℂ, ∀ t, c t = p.eval t

namespace ScalarCurve

theorem const (a : ℂ) : ScalarCurve (fun _ ↦ a) := ⟨Polynomial.C a, fun _ ↦ by simp⟩

theorem param : ScalarCurve (fun t ↦ t) := ⟨Polynomial.X, fun _ ↦ by simp⟩

theorem add {c f : ℂ → ℂ} (hc : ScalarCurve c) (hf : ScalarCurve f) :
    ScalarCurve (fun t ↦ c t + f t) := by
  obtain ⟨p,hp⟩ := hc
  obtain ⟨q,hq⟩ := hf
  exact ⟨p+q,fun t ↦ by simp only [hp, hq, Polynomial.eval_add]⟩

theorem mul {c f : ℂ → ℂ} (hc : ScalarCurve c) (hf : ScalarCurve f) :
    ScalarCurve (fun t ↦ c t * f t) := by
  obtain ⟨p,hp⟩ := hc
  obtain ⟨q,hq⟩ := hf
  exact ⟨p*q,fun t ↦ by simp only [hp, hq, Polynomial.eval_mul]⟩

theorem pow {c : ℂ → ℂ} (hc : ScalarCurve c) (n : ℕ) :
    ScalarCurve (fun t ↦ c t ^ n) := by
  obtain ⟨p,hp⟩ := hc
  exact ⟨p^n,fun t ↦ by simp only [hp, Polynomial.eval_pow]⟩

end ScalarCurve

variable {d : ℕ}

def VecCurve (F : ℂ → Vec d) := ∀ i, ScalarCurve (fun t ↦ F t i)

namespace VecCurve

theorem const (a : Vec d) : VecCurve (fun _ ↦ a) := fun _ ↦ ScalarCurve.const _

theorem add {F G : ℂ → Vec d} (hF : VecCurve F) (hG : VecCurve G) :
    VecCurve (fun t ↦ F t + G t) := fun _ ↦ (hF _).add (hG _)

theorem smul {c : ℂ → ℂ} {F : ℂ → Vec d} (hc : ScalarCurve c) (hF : VecCurve F) :
    VecCurve (fun t ↦ c t • F t) := fun _ ↦ hc.mul (hF _)

theorem sum {ι : Type} [Fintype ι] {F : ℂ → ι → Vec d}
    (hF : ∀ i, VecCurve (fun t ↦ F t i)) : VecCurve (fun t ↦ ∑ i, F t i) := by
  classical
  suffices ∀ S : Finset ι, VecCurve (fun t ↦ ∑ i ∈ S, F t i) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (0 : Vec d)
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i).add ih

end VecCurve

theorem curve_on_basis {ι : Type} [Fintype ι] (B : Basis ι ℂ (Vec d)) {F : ℂ → Law d}
    (h : ∀ i j, VecCurve (fun t ↦ F t (B i) (B j))) : PolynomialCurve F := by
  have hh (x y : Vec d) : VecCurve (fun t ↦ F t x y) := by
    rw [← B.sum_repr x, ← B.sum_repr y]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
    exact VecCurve.sum fun i ↦ VecCurve.sum fun j ↦
      VecCurve.smul (ScalarCurve.const _) (VecCurve.smul (ScalarCurve.const _) (h j i))
  rintro ⟨i,j,k⟩
  exact hh (basisVector i) (basisVector j) k

namespace TwoStrings

variable {e b : ℕ} (B : Frame e b d)

theorem Y_curve {L : ℂ → Rule} (ht : ScalarCurve (fun t ↦ (L t).tip)) (i : ℕ) :
    VecCurve (fun t ↦ Y B (L t) i) := by
  by_cases h : i < b
  · simp only [Y, dif_pos h]
    exact VecCurve.const _
  simp only [Y, dif_neg h]
  exact VecCurve.smul ht (VecCurve.const _)

theorem curve {L : ℂ → Rule} (ht : ScalarCurve (fun t ↦ (L t).tip))
    (hs : ∀ i, VecCurve (fun t ↦ square B (L t) i)) :
    PolynomialCurve (fun t ↦ law B (L t)) := by
  apply curve_on_basis B
  rintro (i|i) (j|j) <;> simp only [on_basis, products]
  · exact VecCurve.const _
  · exact Y_curve B ht _
  · exact Y_curve B ht _
  · exact hs _

theorem law_eq {L M : Rule} (ht : L.tip = M.tip)
    (hs : ∀ i, square B L i = square B M i) : law B L = law B M := by
  refine B.ext fun i ↦ B.ext fun j ↦ ?_
  rcases i with i|i <;> rcases j with j|j <;> simp only [on_basis, products, hs, Y, ht]

end TwoStrings

end FiniteHilbert
