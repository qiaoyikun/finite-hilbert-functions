import FiniteHilbert.ProjectionTest
import FiniteHilbert.OrderedRoots
import Mathlib.Tactic.FieldSimp

/-! Polynomial tests on a principal open of the space of projection representatives. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SingularPencil
namespace FiniteHilbert.Segre

open MvPolynomial

variable {m n q d : ℕ} {B : Projection n q} {x y : Classes [1,n,q]}
variable {F : Law m → Vec d} {D : Law m → ℂ}

theorem clear (hf : ∀ i, PolyOn lawCoordinates (fun z ↦ F z i))
    (hd : PolyOn lawCoordinates D) (p : MvPolynomial (Fin d) ℂ) :
    ∃ k : ℕ, PolyOn lawCoordinates
      (fun z ↦ eval (fun i ↦ F z i / D z) p * D z ^ k) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0,(PolyOn.const _ c).congr fun z ↦ by rw [eval_C,pow_zero,mul_one]⟩
  | add p q hp hq =>
    obtain ⟨k,hk⟩ := hp
    obtain ⟨l,hl⟩ := hq
    refine ⟨k+l,((hk.mul (hd.pow l)).add (hl.mul (hd.pow k))).congr fun z ↦ ?_⟩
    rw [map_add,pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨k,hk⟩ := hp
    refine ⟨k+2,(hk.mul ((hf i).mul hd)).congr fun z ↦ ?_⟩
    rw [map_mul,eval_X,pow_add]
    by_cases h : D z = 0
    · simp [h]
    field_simp
    ring

theorem ratio_limit (h : y ≤ x) (hb : law B ∈ orbit y)
    {F : Law (n+q) → Vec d} {D : Law (n+q) → ℂ} {S : Set (Vec d)}
    (hf : ∀ i, PolyOn lawCoordinates fun z ↦ F z i) (hd : PolyOn lawCoordinates D)
    (hn : D (law B) ≠ 0)
    (hs : ∀ A : Projection n q, law A ∈ orbit x → D (law A) ≠ 0 →
      (fun i ↦ F (law A) i / D (law A)) ∈ S) :
    BinaryForms.Limit S (fun i ↦ F (law B) i / D (law B)) := by
  intro p hp
  obtain ⟨k,hk⟩ := clear hf hd p
  have he := class_test h hb (hk.mul hd) (by
    intro A ha
    by_cases ht : D (law A) = 0
    · rw [ht,mul_zero]
    rw [hp _ (hs A ha ht),zero_mul,zero_mul])
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn)).resolve_right
    (pow_ne_zero _ hn)

end FiniteHilbert.Segre
