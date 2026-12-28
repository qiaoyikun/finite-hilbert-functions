import FiniteHilbert.TraceRead
import FiniteHilbert.DensePolynomial

/-! Read the trace contractions as polynomials in the root. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {φ : K →+* ℂ}
variable {n d j k m t : ℕ} {z : ℂ} {u : Fin d → ℂ} {i : Fin d}
variable {B : Grid K} {Y : Grid ℂ}

def numerator (B : Grid K) (j s : ℕ) : K :=
  ∑ k ∈ Finset.range (height B), if k+1+s ≤ height B then
    entry B 0 (k+1+s) * column B j k else 0

theorem numerator_map (φ : K →+* L) (B : Grid K) (j s : ℕ) :
    φ (numerator B j s) = numerator (send φ B) j s := by
  have he : height (send φ B) = height B := by simp [height,send]
  simp only [numerator,map_sum,he,apply_ite φ,map_mul,column,entry_map,map_zero]

noncomputable def numeratorPoly (Y : Grid ℂ) (j : ℕ) :=
  Dense.expand (RingHom.id ℂ) (height Y) (numerator Y j)

theorem reads_numerator (φ : K →+* ℂ) (B : Grid K) (j : ℕ) :
    Reads φ (height B) (numerator B j) (numeratorPoly (send φ B) j) := by
  rw [numeratorPoly,show height (send φ B) = height B by simp [height,send]]
  refine ⟨(reads_expand _ _ _).bound,fun i hi ↦ ?_⟩
  rw [expand_coeff,if_pos hi,numerator_map,RingHom.id_apply]

theorem shifted_sum (a : ℕ → K) (b z : K) (n k : ℕ) :
    (∑ s ∈ Finset.range (n+1), (if k+1+s ≤ n then a (k+1+s)*b else 0) * z^s) =
    divided n a z k * b := by
  simp only [ite_mul,zero_mul,← Finset.sum_filter,divided,Finset.sum_mul]
  refine Finset.sum_bij (fun s _ ↦ k+1+s) ?_ ?_ ?_ ?_
  · intro s hs
    exact Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _,(Finset.mem_filter.mp hs).2⟩
  · intro s _ l _ he
    exact Nat.add_left_cancel he
  · intro r hr
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hr
    exact ⟨r-(k+1),Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩,Nat.add_sub_of_le hl⟩
  intro s _
  rw [Nat.add_sub_cancel_left]
  ring

theorem numerator_eval (Y : Grid ℂ) (j : ℕ) (z : ℂ) :
    (numeratorPoly Y j).eval z = atRoot Y z j := by
  simp only [numeratorPoly,Dense.expand,eval_finset_sum,eval_mul,eval_pow,eval_C,eval_X,
    RingHom.id_apply,numerator,Finset.sum_mul,atRoot,contract]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ shifted_sum _ _ _ _ k

end FiniteHilbert.Moments
