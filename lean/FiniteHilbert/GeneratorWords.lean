import FiniteHilbert.ScalarVariation
import FiniteHilbert.RelationReduction
import HilbertModality.LawComparison

/-!
# Words in an arbitrary list of generators

A framed algebra supplies the value of every positive monomial. Only
the values on the selected basis and defining relations have to be
computed in a particular chart. The value at exponent zero is unused.
-/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Variation
variable {H : HF} {n d : ℕ}

theorem words_exist {β : Law (radicalDim H)} (hβ : β ∈ X H) (g : Images n (radicalDim H)) :
    ∃ W, Table β W ∧ ∀ i, W (gen i) = g i := by
  obtain ⟨A,_,f,hi,_,hf⟩ := (lawRealization H).2.1 β hβ
  let V (m : Powers n) := ∏ i, f (g i) ^ m i
  have add (m k) : V (m+k) = V m * V k := by simp [V,pow_add,Finset.prod_mul_distrib]
  have one (i) : V (gen i) = f (g i) := by
    rw [show V (gen i) = _ from Finset.prod_eq_single_of_mem i (Finset.mem_univ _)
      (f := fun j ↦ f (g j) ^ gen i j) (by intro j _ h; simp [gen,Pi.single_apply,h])]
    simp [gen]
  have pos (m : Powers n) (hm : m ≠ 0) : ∃ v, f v = V m := by
    refine Variation.induction (P := fun k ↦ ∃ v, f v = V k) hm
      (fun i ↦ ⟨g i,(one i).symm⟩) ?_
    rintro i k _ ⟨v,hv⟩
    exact ⟨β (g i) v,by rw [hf,add,one,hv]⟩
  have all (m : Powers n) : ∃ v, m ≠ 0 → f v = V m := by
    by_cases hm : m = 0
    · exact ⟨0,fun hn ↦ (hn hm).elim⟩
    obtain ⟨v,hv⟩ := pos m hm
    exact ⟨v,fun _ ↦ hv⟩
  choose W hw using all
  refine ⟨W,⟨hβ.2.1,hβ.2.2.1,?_⟩,fun i ↦ hi ((hw _ (gen_ne i)).trans (one i))⟩
  intro m k hm hk
  have hn : m+k ≠ 0 := fun h ↦ hm (add_eq_zero.mp h).1
  exact hi (by rw [hf,hw m hm,hw k hk,hw _ hn,add])

variable {β : Law d} {W : Powers n → Vec d} {I : Type} {B : Basis I ℂ (Vec d)}

theorem Chart.agree_above (C : Chart β W B) {e : ℕ} (he : powerFromOne β e = ⊥)
    (hp : 0 < e) {m t k : Powers n} {u : Images n d}
    (hm : m ≠ 0) (hu : C.Agree u m) (ht : C.Agree u t) (hd : degree t = e)
    {c : ℂ} (h : W m = c • W t) (hle : m ≤ k) : C.Agree u k := by
  obtain ⟨w,rfl⟩ := exists_add_of_le hle
  by_cases hw : w = 0
  · rwa [hw,add_zero]
  exact C.agree_multiple he hp hm hw hu ht hd h

theorem Chart.agree_zero (C : Chart β W B) {m k : Powers n} {u : Images n d}
    (hm : m ≠ 0) (hu : C.Agree u m) (h : W m = 0) (hle : m ≤ k) : C.Agree u k := by
  obtain ⟨w,rfl⟩ := exists_add_of_le hle
  by_cases hw : w = 0
  · rwa [hw,add_zero]
  rw [Agree,← C.mul hm hw,C.product hm hw,← show C.extend u (W m) = _ from hu,
    h]
  simp

theorem triple_le {p q r i j k : ℕ} (h : p ≤ i) (h' : q ≤ j) (h'' : r ≤ k) :
    (![p,q,r] : Powers 3) ≤ ![i,j,k] := by
  intro l
  fin_cases l
  · exact h
  · exact h'
  · exact h''

theorem vary_coords (β : Law d) (w : Powers 3 → Vec d) (u : Images 3 d) {p q r : ℕ}
    (h : 2 ≤ p+q+r) :
    vary β w ![p,q,r] u = (p : ℂ) • β (w ![p-1,q,r]) (u 0) +
      (q : ℂ) • β (w ![p,q-1,r]) (u 1) + (r : ℂ) • β (w ![p,q,r-1]) (u 2) := by
  have he : three (fun i j k ↦ w ![i,j,k]) = w := funext fun a ↦ congrArg w (triple_eq a)
  simpa only [he] using vary_three β (fun i j k ↦ w ![i,j,k]) u h

theorem eval_three {w : Powers 3 → Vec d} {x y z : Vec d}
    (h : ∀ i, w (gen i) = ![x,y,z] i) :
    w ![1,0,0] = x ∧ w ![0,1,0] = y ∧ w ![0,0,1] = z := by
  have zero : (![1,0,0] : Powers 3) = gen 0 := by
    funext i; fin_cases i <;> simp [gen,Pi.single_apply]
  have one : (![0,1,0] : Powers 3) = gen 1 := by
    funext i; fin_cases i <;> simp [gen,Pi.single_apply]
  have two : (![0,0,1] : Powers 3) = gen 2 := by
    funext i; fin_cases i <;> simp [gen,Pi.single_apply]
  rw [zero,one,two,h,h,h]
  exact ⟨rfl,rfl,rfl⟩

theorem Table.eval_mul {w : Powers 3 → Vec d} (T : Table β w)
    (p q r i j k : ℕ) (h : 0 < p+q+r) (h' : 0 < i+j+k) :
    w ![p+i,q+j,r+k] = β (w ![p,q,r]) (w ![i,j,k]) := by
  rw [← add_three,T.mul (triple_ne h) (triple_ne h')]

theorem Table.pure {w : Powers 3 → Vec d} (T : Table β w)
    {P : ℕ → Vec d} (h : w ![1,0,0] = P 1)
    (hp : ∀ {i j}, 0 < i → 0 < j → β (P i) (P j) = P (i+j)) :
    ∀ {i}, 0 < i → w ![i,0,0] = P i := by
  intro i hi
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hi : i = 0
    · subst i; exact h
    rw [T.eval_mul i 0 0 1 0 0 (by omega) (by decide),h,ih (by omega),hp (by omega) (by decide)]

end FiniteHilbert.Variation
