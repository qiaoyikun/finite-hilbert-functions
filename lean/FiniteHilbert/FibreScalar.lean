import FiniteHilbert.VectorCode
import HilbertModality.FiberCells

/-!
# One linear form separating a finite set of vectors

Use the integer parameter a in the weights 1, a, ..., a^(d−1).
Each unequal pair rules out at most d−1 parameters. Use the first
separating integer so the choice commutes with conjugation.
-/

noncomputable section
open HilbertModality Polynomial
namespace FiniteHilbert.Codes

variable {ι : Type} [Fintype ι] {S : Set (ι → ℂ)}

def linear (a : ℕ) (x : ι → ℂ) : ℂ := (vector x).eval a

theorem linear_eq (a : ℕ) (x : ι → ℂ) :
    linear a x = ∑ i, x i * (a : ℂ) ^ pos i := by
  simp only [linear,vector,Polynomial.eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]

theorem linear_map (a : ℕ) (σ : ℂ ≃+* ℂ) (x : ι → ℂ) :
    linear a (σ ∘ x) = σ (linear a x) := by
  simp only [linear_eq,Function.comp_apply,map_sum,map_mul,map_pow,map_natCast]

theorem linear_poly {Ω κ : Type} {x : Ω → κ → ℂ} {f : Ω → ι → ℂ}
    (hf : ∀ i, PolyOn x (fun z ↦ f z i)) (a : ℕ) :
    PolyOn x (fun z ↦ linear a (f z)) := by
  simp only [linear_eq]
  exact PolyOn.sum (fun i ↦ (hf i).mul (PolyOn.const _ _))

theorem exists_separating (h : S.Finite) :
    ∃ a ≤ S.ncard ^ 2 * (Fintype.card ι - 1), Set.InjOn (linear a) S := by
  classical
  let s := h.toFinset
  let bad (p : (ι → ℂ) × (ι → ℂ)) := (vector p.1 - vector p.2).roots.toFinset
  have hb (p) : (bad p).card ≤ Fintype.card ι - 1 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      ((natDegree_sub_le _ _).trans (max_le (vector_degree _) (vector_degree _))))
  let B := S.ncard ^ 2 * (Fintype.card ι - 1)
  have hc : ((s ×ˢ s).biUnion bad).card ≤ B := by
    refine (Finset.card_biUnion_le_card_mul _ bad _ (fun p _ ↦ hb p)).trans ?_
    rw [Finset.card_product,show s.card = S.ncard from (Set.ncard_eq_toFinset_card S h).symm]
    exact le_of_eq (by simp only [B,pow_two])
  let d := (Finset.range (B+1)).image (fun i : ℕ ↦ (i : ℂ))
  have hd : d.card = B+1 := by
    unfold d
    rw [Finset.card_image_of_injective _ Nat.cast_injective,Finset.card_range]
  obtain ⟨z,hz,hb'⟩ := Finset.exists_mem_notMem_of_card_lt_card (hc.trans_lt
    (show B < d.card by omega))
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
  refine ⟨a,Nat.le_of_lt_succ (Finset.mem_range.mp ha),?_⟩
  intro x hx y hy he
  by_contra hn
  apply hb'
  apply Finset.mem_biUnion.mpr
  refine ⟨(x,y),Finset.mem_product.mpr ⟨h.mem_toFinset.mpr hx,h.mem_toFinset.mpr hy⟩,?_⟩
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots (sub_ne_zero.mpr (vector_injective.ne hn))).mpr
  rw [Polynomial.IsRoot,eval_sub,sub_eq_zero]
  exact he


theorem some_linear (h : S.Finite) : ∃ a, Set.InjOn (linear a) S := by
  obtain ⟨a,_,ha⟩ := exists_separating h
  exact ⟨a,ha⟩

open scoped Classical in
def first (h : S.Finite) : ℕ := Nat.find (some_linear h)

theorem first_injective (h : S.Finite) : Set.InjOn (linear (first h)) S := by
  classical
  exact Nat.find_spec (some_linear h)

theorem first_le (h : S.Finite) {a : ℕ} (ha : Set.InjOn (linear a) S) : first h ≤ a := by
  classical
  exact Nat.find_min' (some_linear h) ha

theorem first_bound (h : S.Finite) :
    first h ≤ S.ncard ^ 2 * (Fintype.card ι - 1) := by
  obtain ⟨_,hb,hi⟩ := exists_separating h
  exact (first_le h hi).trans hb

theorem first_iff (h : S.Finite) (a : ℕ) :
    first h = a ↔ Set.InjOn (linear a) S ∧ ∀ b : Fin a, ¬Set.InjOn (linear b.val) S := by
  constructor
  · rintro rfl
    exact ⟨first_injective h,fun b hb ↦ Nat.not_lt_of_le (first_le h hb) b.isLt⟩
  rintro ⟨ha,hb⟩
  exact le_antisymm (first_le h ha) (le_of_not_gt fun he ↦ hb ⟨_,he⟩ (first_injective h))

theorem first_mono {T : Set (ι → ℂ)} (h : S.Finite) (g : T.Finite)
    (σ : ℂ ≃+* ℂ) (ht : ∀ x ∈ S, σ ∘ x ∈ T) :
    first h ≤ first g := by
  apply first_le h
  intro x hx y hy he
  have e := first_injective g (ht _ hx) (ht _ hy) (by rw [linear_map,linear_map,he])
  exact funext fun i ↦ σ.injective (congrFun e i)

end FiniteHilbert.Codes
