import FiniteHilbert.BinaryRealizations
import FiniteHilbert.BinaryProfiles
import FiniteHilbert.BinaryClass

/-!
# Monic inputs map onto both class spaces
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal FiniteHilbert.Presentation
open HilbertModality.Binary (Gen)
namespace FiniteHilbert.BinaryForms

variable {L M : HF} {d : ℕ} {t : ℕ → ℂ}

def atRelation (hd : 2 ≤ d) (t : ℕ → ℂ) : Classes (relations d) :=
  (single hd).point (monic_ne (suffix d) t)

def atOutput (hd : 2 ≤ d) (t : ℕ → ℂ) : Classes (outputs d) :=
  (duality hd).dual (atRelation hd t)

theorem atRelation_iff (hd : 2 ≤ d) {a : Classes (relations d)} :
    a = atRelation hd t ↔ Satisfies a.out.val d t := by
  have he := satisfies_iff (t := t) (single hd) (a := a)
  rw [deg_suffix hd] at he
  exact he.symm

theorem atRelation_surjective (hd : 2 ≤ d) :
    Function.Surjective (atRelation hd) := by
  intro a
  obtain ⟨u,rfl⟩ := algebra_surjective (single hd) a
  refine ⟨binomialCoordinates (suffix d) (affine _ u),?_⟩
  unfold atRelation algebra
  congr 1
  exact monic_affine u

theorem atOutput_surjective (hd : 2 ≤ d) :
    Function.Surjective (atOutput hd) :=
  (duality hd).dualEquiv.surjective.comp (atRelation_surjective hd)

theorem dual_presented {K : HF} (h : Paired (two L) K) (g : Shape (two L) 1)
    (hk : ∃ M, K = two M) {b : Classes K} (hb : b = h.dual (g.point (monic_ne L t))) :
    ∃ x y, ScalarTail.Presented b.out.val x y (lastDegree K) (lastDegree K) t := by
  obtain ⟨M,rfl⟩ := hk
  exact dual_presentation h g hb

theorem output_two (hd : 2 ≤ d) : ∃ M, outputs d = two M := by
  have hh := Terminal.head 2 1 hd
  have he := Terminal.emb 2 1 hd
  unfold outputs
  generalize profile 2 d 1 = H at hh he ⊢
  match H with
  | [] => simp at hh
  | [_] => simp [embDim,coeff] at he
  | a :: b :: L =>
    change b = 2 at he
    simp at hh
    exact ⟨L,by rw [he,hh]⟩

theorem output_presented (hd : 2 ≤ d) (t : ℕ → ℂ) :
    ∃ x y, ScalarTail.Presented (atOutput hd t).out.val x y d d t := by
  have e := dual_presented (duality hd) (single hd) (output_two hd)
    (b := atOutput hd t) (t := t) rfl
  rwa [show lastDegree (outputs d) = d from Terminal.degree _ _ _] at e

end FiniteHilbert.BinaryForms
