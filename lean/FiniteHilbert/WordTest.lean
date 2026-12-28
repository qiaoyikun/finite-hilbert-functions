import FiniteHilbert.ShiftedBasis
import FiniteHilbert.PolynomialTests

/-!
# A word basis test on the space of laws

Use an arbitrary ordering of the letters in each word, fixed before
varying the law. These evaluations are polynomial on the whole tensor
space and have the expected value on the associative commutative locus.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Monomial

variable {n d e : ℕ} {β γ : Law d}

def evalList (b : Law d) (x : Fin n → Vec d) : List (Fin n) → Vec d
  | [] => 0
  | i :: l => if l = [] then x i else b (x i) (evalList b x l)

def evaluateWord (b : Law d) (x : Fin n → Vec d) (w : Word n) :=
  evalList b x w.toList

theorem poly_evalList (x : Fin n → Vec d) (l : List (Fin n)) :
    PolyVector (fun b ↦ evalList b x l) := by
  induction l with
  | nil => exact PolyVector.const _
  | cons i l ih =>
    by_cases h : l = []
    · simp only [evalList,if_pos h]
      exact PolyVector.const _
    simp only [evalList,if_neg h]
    exact (PolyVector.const _).mul ih

theorem evalList_equivariant {f : Vec d ≃ₗ[ℂ] Vec d}
    (hf : ∀ a b, f (β a b) = γ (f a) (f b)) (x : Fin n → Vec d) (l : List (Fin n)) :
    f (evalList β x l) = evalList γ (f ∘ x) l := by
  induction l with
  | nil => exact map_zero f
  | cons i l ih =>
    rw [evalList,evalList]
    split
    · rfl
    rw [hf,ih]
    rfl

theorem evalList_of_mul (x : Fin n → Vec d) (F : Word n → Vec d) (hz : F 0 = 0)
    (hx : ∀ i, F {i} = x i)
    (hm : ∀ u v : Word n, u ≠ 0 → v ≠ 0 → F (u+v) = β (F u) (F v))
    (l : List (Fin n)) : evalList β x l = F l := by
  induction l with
  | nil => exact hz.symm
  | cons i l ih =>
    by_cases h : l = []
    · subst l
      exact (hx i).symm
    have hn : (l : Word n) ≠ 0 := by simpa using h
    rw [evalList,if_neg h,ih,show ((i::l) : Word n) = i ::ₘ (l : Word n) from rfl,← Multiset.singleton_add,
      hm _ _ (Multiset.singleton_ne_zero i) hn,hx]

theorem word_of_mul (x : Fin n → Vec d) (F : Word n → Vec d) (hz : F 0 = 0)
    (hx : ∀ i, F {i} = x i)
    (hm : ∀ u v : Word n, u ≠ 0 → v ≠ 0 → F (u+v) = β (F u) (F v))
    (w : Word n) : evaluateWord β x w = F w := by
  rw [evaluateWord,evalList_of_mul x F hz hx hm,Multiset.coe_toList]

namespace Table

variable (T : Table n e β)

def letters (i : Fin n) := T.mark {i}

theorem eval_letters (w : Word n) : evaluateWord β T.letters w = T.mark w :=
  word_of_mul _ T.mark T.alphabet.empty (fun _ ↦ rfl) T.mark_mul w

def lift (x : Vec d) : Poly n := ∑ i, x i • mon (T.label i)

theorem select_lift (x : Vec d) : T.select (T.lift x) = x := by
  rw [lift,map_sum]
  conv_rhs => rw [← (Pi.basisFun ℂ (Fin d)).sum_repr x]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,T.select_mon,T.mark_label,Pi.basisFun_repr,Pi.basisFun_apply]
  rfl

def replace (x : Fin n → Vec d) : Poly n →ₐ[ℂ] Poly n := MvPolynomial.aeval (T.lift ∘ x)

theorem positive_replace (x : Fin n → Vec d) : Positive (T.replace x) := by
  intro i
  rw [replace,MvPolynomial.aeval_X,Function.comp_apply,lift]
  exact supported_sum fun k _ ↦ (supported_mon (T.pos k)).smul _

theorem eval_positive {g : Poly n →ₐ[ℂ] Poly n} (hg : Positive g)
    {R : LocalModel} {f : Vec d →ₗ[ℂ] R.carrier}
    (hm : ∀ x y, f (β x y) = f x * f y) (w : Word n) (hw : w ≠ 0) :
    T.evaluate f (g (mon w)) = f (T.select (g (mon w))) := by
  have he : MvPolynomial.constantCoeff (g (mon w)) = 0 := by
    rw [MvPolynomial.constantCoeff_eq]
    by_contra hn
    have h := hg.degree w 0 (MvPolynomial.mem_support_iff.mpr hn)
    rw [map_zero,Multiset.card_zero] at h
    exact (Multiset.card_pos.mpr hw).not_ge h
  rw [T.eval_poly hm,he,map_zero,zero_add]
  rfl

theorem eval_replace {R : LocalModel} (hm : ModelsLaw R β)
    (x : Fin n → Vec d) (w : Word n) :
    evaluateWord β x w = T.select (T.replace x (mon w)) := by
  refine word_of_mul x (fun u ↦ T.select (T.replace x (mon u))) ?_ ?_ ?_ w
  · dsimp only
    rw [mon_zero,map_one]
    exact T.coordinates_one
  · intro i
    dsimp only
    rw [mon_letter,replace,MvPolynomial.aeval_X,Function.comp_apply,T.select_lift]
  obtain ⟨f,hi,_,hm⟩ := hm
  intro u v hu hv
  apply hi
  have he := T.eval_positive (T.positive_replace x) hm
  rw [← he _ (fun h ↦ hu (add_eq_zero.mp h).1),mon_add,map_mul,map_mul,he u hu,he v hv,hm]

end Table
end FiniteHilbert.Monomial
