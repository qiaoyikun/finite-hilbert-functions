import FiniteHilbert.MonomialShear

/-!
# The change of word basis under a shear

On the old standard monomials the substitution is unitriangular. The
highest nonzero coordinate of any vector is therefore unchanged.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Monomial.Table

variable {n d e : ℕ} {i j : Fin n} {β : Law d} (T : Table n e β)

def column (i j : Fin n) (w : Word n) : Vec d :=
  T.coordinates (Shear.subst i j (mon w))

theorem top {k : Fin d} {w : Word n} (h : i < j) (hk : weight e w ≤ weight e (T.label k)) :
    T.column i j w k = if w = T.label k then 1 else 0 :=
  Shear.leading h hk

theorem gained (h : i < j) {w : Word n} (hw : {i}+w ∈ T.diagram) :
    T.column i j ({j}+w) ≠ 0 := by
  rcases (T.mem_diagram _).mp hw with he|⟨k,hk⟩
  · exact (Multiset.singleton_ne_zero i (add_eq_zero.mp he).1).elim
  intro hz
  have hc : MvPolynomial.coeff (T.label k).toFinsupp
      (Shear.subst i j (mon ({j}+w))) = 0 := congrFun hz k
  rw [hk,Shear.first_change h] at hc
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) hc

def triangular (i j : Fin n) : Vec d →ₗ[ℂ] Vec d :=
  (Pi.basisFun ℂ (Fin d)).constr ℂ (fun k ↦ T.column i j (T.label k))

theorem tri_apply (i j : Fin n) (k : Fin d) :
    T.triangular i j (basisVector k) = T.column i j (T.label k) :=
  by
    have h : (Pi.basisFun ℂ (Fin d)) k = basisVector k := Pi.basisFun_apply _ _ _
    rw [triangular,← h,Basis.constr_basis]

def level (k : Fin d) := weight e (T.label k)

theorem tri_highest (h : i < j) {x : Vec d} (hx : x ≠ 0) :
    ∃ k : Fin d, x k ≠ 0 ∧ T.triangular i j x k = x k := by
  have hn : (Finset.univ.filter (fun k ↦ x k ≠ 0)).Nonempty := by
    by_contra! hu
    apply hx
    exact funext fun k ↦ by_contra fun hk ↦
      hu ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  obtain ⟨k,hk,hle⟩ := Finset.exists_max_image _ T.level hn
  refine ⟨k,(Finset.mem_filter.mp hk).2,?_⟩
  let B := Pi.basisFun ℂ (Fin d)
  conv_lhs => rw [← B.sum_repr x,map_sum,Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · rw [map_smul,Pi.smul_apply,Pi.basisFun_repr,Pi.basisFun_apply]
    change x k * T.triangular i j (basisVector k) k = x k
    rw [T.tri_apply,T.top h le_rfl,if_pos rfl,mul_one]
  intro l _ hl
  rw [map_smul,Pi.smul_apply,Pi.basisFun_repr,Pi.basisFun_apply]
  change x l * T.triangular i j (basisVector l) k = 0
  by_cases hz : x l = 0
  · rw [hz,zero_mul]
  rw [T.tri_apply,T.top h (hle l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)),
    if_neg (fun he ↦ hl (T.injective he)),mul_zero]

theorem tri_injective (h : i < j) : Function.Injective (T.triangular i j) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  show x = 0
  by_contra hn
  obtain ⟨k,hk,he⟩ := T.tri_highest h hn
  exact hk (he.symm.trans (congrFun (LinearMap.mem_ker.mp hx) k))


def triEquiv (h : i < j) : Vec d ≃ₗ[ℂ] Vec d :=
  LinearEquiv.ofBijective (T.triangular i j)
    ⟨T.tri_injective h,LinearMap.surjective_of_injective (T.tri_injective h)⟩

theorem columns_span (h : i < j) : ⊤ ≤ Submodule.span ℂ (Set.range (T.column i j)) := by
  intro x _
  obtain ⟨v,rfl⟩ := LinearMap.surjective_of_injective (T.tri_injective h) x
  rw [← (Pi.basisFun ℂ (Fin d)).sum_repr v,map_sum]
  apply Submodule.sum_mem
  intro k _
  rw [map_smul,show (Pi.basisFun ℂ (Fin d)) k = basisVector k from Pi.basisFun_apply _ _ _,
    T.tri_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)

theorem column_zero (i j : Fin n) {w : Word n} (hw : e < w.card) :
    T.column i j w = 0 := by
  obtain ⟨r,v,hv,rfl⟩ := split_word j w
  rw [Multiset.card_add,Multiset.card_replicate] at hw
  funext k
  show MvPolynomial.coeff (T.label k).toFinsupp _ = 0
  rw [Shear.coeff_expand _ _ hv]
  refine Finset.sum_eq_zero fun l hl ↦ if_neg ?_
  intro he
  have h := T.bound k
  rw [← he,Shear.change,Multiset.card_add,Multiset.card_add,Multiset.card_replicate,
    Multiset.card_replicate] at h
  have := Finset.mem_range.mp hl
  omega

theorem column_mul {A : LocalModel} (hm : ModelsLaw A β) (i j : Fin n)
    (u v : Word n) (hu : u ≠ 0) (hv : v ≠ 0) :
    T.column i j (u+v) = β (T.column i j u) (T.column i j v) := by
  obtain ⟨f,hi,_,hm⟩ := hm
  have he (w : Word n) (hw : w ≠ 0) :
      T.evaluate f (Shear.subst i j (mon w)) = f (T.column i j w) := by
    rw [T.eval_poly hm,Shear.constant_zero _ _ hw,map_zero,zero_add]
    rfl
  apply hi
  rw [← he _ (fun h ↦ hu (add_eq_zero.mp h).1),mon_add,map_mul,map_mul,he u hu,he v hv,hm]

/-- The alphabet on the same algebra after one elementary substitution. -/
def changed {A : LocalModel} (hm : ModelsLaw A β) (h : i < j) : Alphabet n e β where
  read := T.column i j
  empty := by rw [column,mon_zero,map_one,T.coordinates_one]
  mul := T.column_mul hm i j
  cutoff _ := T.column_zero i j
  spans := T.columns_span h

end FiniteHilbert.Monomial.Table
