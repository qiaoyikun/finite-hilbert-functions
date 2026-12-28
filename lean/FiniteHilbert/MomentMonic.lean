import FiniteHilbert.MomentProjection
import FiniteHilbert.BinarySplitInput

/-! Reading a monic binary form with the binomial coordinates used by both diagrams. -/
open HilbertModality hiding X
open Polynomial FiniteHilbert.Terminal FiniteHilbert.Presentation FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {d j k : ℕ} {H : HF}
variable {φ : K →+* ℂ} {ψ : L →+* ℂ} {u v : Fin d → ℂ}

def monicSystem (d : ℕ) (t : ℕ → K) : System d K :=
  system d fun j ↦ if j = 0 then 1 else (d.choose j : K) * t j

theorem read_shape {F : HF} (g : Shape (two F) 1)
    (hg : ∀ u, fiberDimension (algebra g u) = min 3 (distinct u))
    (he : deg F = d) (φ : K →+* ℂ) (t : ℕ → K) :
    ∃ u, Represents φ (monicSystem d t) u ∧
      g.point (monic_ne F (φ ∘ t)) =
        (cast (congrArg (BinaryForms.Diagram (two F)) he) (fromShape g hg)).map (-u) := by
  subst d
  obtain ⟨v,hv⟩ := BinaryForms.factor _ (monic_lead F (φ ∘ t))
  refine ⟨-v,?_,?_⟩
  · have hq : LongScalar.split (-v) = dehom F (monic F (φ ∘ t)) := by
      rw [hv,affine_polynomial]
      simp [LongScalar.split,sub_eq_add_neg]
    apply represents
    intro j hj
    rw [reversed _ hj,hq]
    by_cases h0 : j = 0
    · rw [if_pos h0,map_one,h0,Nat.sub_zero]
      exact (monic_lead F _).symm
    rw [if_neg h0,map_mul,map_natCast]
    exact (monic_entry (φ ∘ t) (Nat.pos_of_ne_zero h0) hj).symm
  · rw [neg_neg]
    change _ = g.point (affine_ne v)
    congr 1

theorem read_monic (hd : 2 ≤ d) (φ : K →+* ℂ) (t : ℕ → K) :
    ∃ u, Represents φ (monicSystem d t) u ∧
      atRelation hd (φ ∘ t) = (relationDiagram hd).map (-u) ∧
      atOutput hd (φ ∘ t) = (outputDiagram hd).map (-u) := by
  obtain ⟨u,h,he⟩ := read_shape (single hd) (fiber_algebra hd) (deg_suffix hd) φ t
  exact ⟨u,h,he,congrArg (duality hd).dual he⟩

end FiniteHilbert.Moments
