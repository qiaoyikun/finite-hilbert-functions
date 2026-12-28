import FiniteHilbert.DefinitionFields
import FiniteHilbert.ComplexRank

/-!
# The number of parameters needed to define an unmarked class

All choices are over the given base k inside the fixed ambient field ℂ.
No ordering or presentation is attached to the algebra.
-/

noncomputable section
open HilbertModality FiniteHilbert.Descent
namespace FiniteHilbert.Parameters

variable {H : HF} (k : Subfield ℂ) (a : Classes H)

def Uses (n : ℕ) : Prop :=
  ∃ S : Set ℂ, S.Finite ∧ S.ncard ≤ n ∧ HasForm (fieldOf k S) a

theorem exists_uses : ∃ n, Uses k a n :=
  ⟨_,parameters a,parameters_finite a,le_rfl,hasForm_of_parameters (subset_fieldOf k _)⟩

/-- Least number of complex parameters, with algebraic extensions allowed. -/
def count : ℕ := sInf {n | Uses k a n}

theorem realizes : Uses k a (count k a) :=
  Nat.sInf_mem (show {n | Uses k a n}.Nonempty from exists_uses k a)

theorem count_le_iff {n : ℕ} : count k a ≤ n ↔ Uses k a n := by
  constructor
  · intro h
    obtain ⟨S,hf,hs,ha⟩ := realizes k a
    exact ⟨S,hf,hs.trans h,ha⟩
  exact fun h ↦ Nat.sInf_le h

theorem count_zero : count k a = 0 ↔ HasForm (fieldOf k ∅) a := by
  rw [← Nat.le_zero,count_le_iff]
  constructor
  · rintro ⟨S,hf,hs,ha⟩
    have he := (Set.ncard_eq_zero hf).mp (Nat.eq_zero_of_le_zero hs)
    rwa [he] at ha
  exact fun h ↦ ⟨∅,Set.finite_empty,by simp,h⟩

theorem count_le_rank {B : Set ℂ} (hB : B.Finite)
    (h : ∀ K : Subfield ℂ, B ⊆ K → HasForm K a) :
    count k a ≤ trSize k B := by
  obtain ⟨S,_,hs,he,hf⟩ := select_basis k hB
  refine (count_le_iff k a).mpr ⟨S,hs,he.le,h _ ?_⟩
  rw [hf]
  exact subset_fieldOf _ _

end FiniteHilbert.Parameters
