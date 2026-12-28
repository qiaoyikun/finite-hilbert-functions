import FiniteHilbert.MomentSelection

/-! One simple root for each pointed projective orbit of a given binary form. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] [DecidableEq K] {d n k j : ℕ}
variable {φ : K →+* ℂ} {u v : Fin d → ℂ} {S T : System d K}

variable {z : ℂ} {t : ℕ}

structure Resolvent (K : Type*) where
  point : ℕ
  degree : ℕ
  coeffs : Array K
  deriving Repr

def System.resolve (S : System d K) : Resolvent K :=
  let f := S.vectors
  let t := (S.select f).1
  let eq := (S.row f t).equation
  ⟨t,eq.1,eq.2⟩

noncomputable def rootsAt (u : Fin d → ℂ) (t : ℕ) : ℂ[X] :=
  distinctProduct (BinaryForms.support (sample u t))

theorem rootsAt_zero : (rootsAt u t).eval z = 0 ↔ ∃ i, sample u t i = z := by
  simp only [rootsAt,distinctProduct_zero,BinaryForms.support,Finset.mem_image,
    Finset.mem_univ,true_and]

theorem Represents.resolves (h : Represents φ S u) :
    let E := S.resolve
    let Q := rootsAt (-u) E.point
    E.point ≤ limit d (BinaryForms.distinct (-u)) ∧
      E.degree = (signals (-u)).card ∧ Q.Monic ∧ Q.Separable ∧
      Q.natDegree = E.degree ∧ Reads φ E.degree (get E.coeffs) Q := by
  have he := (h.row S.choice).equation
  exact ⟨h.maximizes.index,he.1.trans h.chosen,distinctProduct_monic _,
    distinctProduct_separable _,(distinctProduct_degree _).trans he.1.symm,he.2⟩

theorem Represents.first (h : Represents φ S u) (ht : t < S.choice) :
    ¬ Set.InjOn (eval (t : ℂ)) (signals (-u) : Set ℂ[X]) := by
  intro hi
  have he := h.maximizes.first t ht
  rw [← h.maximizes.value,← System.choice,h.chosen,(sample_eq _ _).mpr hi] at he
  exact Nat.lt_irrefl _ he

theorem separates_iff (h : Set.InjOn (eval (t : ℂ)) (signals u : Set ℂ[X])) (i j : Fin d) :
    sample u t i = sample u t j ↔ Marked.vector u i = Marked.vector u j := by
  rw [← signal_iff]
  refine ⟨fun he ↦ h (mem_signals.mpr ⟨_,rfl⟩) (mem_signals.mpr ⟨_,rfl⟩) he,
    fun he ↦ congrArg (eval _) he⟩

theorem Represents.pointed (h : Represents φ S u) (i j : Fin d) :
    sample (-u) S.resolve.point i = sample (-u) S.resolve.point j ↔
      ∃ σ : Equiv.Perm (Fin d), (-u) ∘ σ ∈ images (-u) ∧ σ i = j :=
  (separates_iff h.separates i j).trans Marked.same_vector

end FiniteHilbert.Moments
