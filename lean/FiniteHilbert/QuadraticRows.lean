import FiniteHilbert.QuadraticClosed
import FiniteHilbert.WordDimension

/-!
# Dimensions of closed quadratic orbits

Record the partners of each variable. A substitution of generators
contributes precisely when the partner set strictly increases.
-/

noncomputable section
open HilbertModality Finset
open scoped Classical
namespace FiniteHilbert.Monomial.Quadratic

variable {n r : ℕ} (A : Shapes n)

def partner (i j : Fin n) : Prop :=
  (min i.val j.val, max i.val j.val) ∈ A.val

def gain (i j : Fin n) : Prop := ∃ k, ¬partner A i k ∧ partner A j k

def flagDim : ℕ := ∑ i, ∑ j, if gain A i j then 1 else 0

theorem gain_iff (i j : Fin n) :
    gain A i j ↔ i < j ∧ partner A i ≠ partner A j := by
  have mono {a b : Fin n} (h : a ≤ b) (k : Fin n) (hk : partner A a k) :
      partner A b k :=
    A.property.up hk (by omega) (by omega) (by omega) (by omega)
  constructor
  · rintro ⟨k,hn,hk⟩
    exact ⟨lt_of_not_ge (fun h ↦ hn (mono h _ hk)),fun e ↦ hn (e.symm ▸ hk)⟩
  rintro ⟨hij,hne⟩
  by_contra h
  apply hne
  exact funext fun k ↦ propext ⟨mono hij.le _,fun hk ↦
    by_contra fun hn ↦ h ⟨k,hn,hk⟩⟩

theorem pair_mem (i k : Fin n) :
    {i}+{k} ∈ base n ∪ words A ↔ partner A i k := by
  rw [mem_union,mem_base,Multiset.card_add,Multiset.card_singleton,Multiset.card_singleton,
    or_iff_right (by decide : ¬ (1:ℕ)+1 ≤ 1)]
  exact pair_words A i k

private theorem degree_le {w : Word n} (hw : w ∈ base n ∪ words A) : w.card ≤ 2 := by
  rcases mem_union.mp hw with h|h
  · exact (mem_base.mp h).trans (by decide)
  exact (words_degree _ h).le

theorem obstruction_iff (i : Fin n) (u : Word n) :
    (i,u) ∈ obstructions (base n ∪ words A) ↔
      ∃ j, u = {j} ∧ gain A i j := by
  constructor
  · intro h
    obtain ⟨hm,t,_,hx,ht⟩ := mem_filter.mp h
    have hu : u ≠ 0 := (mem_erase.mp (mem_product.mp hm).2).1
    have hb : u.card + t.card ≤ 2 := (Multiset.card_add u t) ▸ degree_le A ht
    have hn : t.card ≠ 0 := fun hz ↦ hx (mem_union.mpr (.inl
      (mem_base.mpr (by rw [Multiset.card_add,hz,Multiset.card_singleton]))))
    have hc := mt Multiset.card_eq_zero.mp hu
    obtain ⟨j,rfl⟩ := Multiset.card_eq_one.mp (show u.card = 1 by omega)
    obtain ⟨k,rfl⟩ := Multiset.card_eq_one.mp (show t.card = 1 by omega)
    exact ⟨j,rfl,k,mt (pair_mem A i k).mpr hx,(pair_mem A j k).mp ht⟩
  rintro ⟨j,rfl,k,hx,ht⟩
  have h (a : Fin n) : ({a} : Word n) ∈ base n ∪ words A :=
    mem_union.mpr (.inl (mem_base.mpr le_rfl))
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_erase.mpr
    ⟨Multiset.singleton_ne_zero _,h j⟩⟩, {k},h k,
    mt (pair_mem A i k).mp hx,(pair_mem A j k).mpr ht⟩

theorem flagDim_eq : flagDim A = (obstructions (base n ∪ words A)).card := by
  have he : flagDim A = (univ.filter (fun p : Fin n × Fin n ↦ gain A p.1 p.2)).card := by
    rw [card_filter,Fintype.sum_prod_type]
    rfl
  rw [he]
  apply card_bij (fun p _ ↦ (p.1,{p.2}))
  · rintro ⟨i,j⟩ h
    exact (obstruction_iff A _ _).mpr ⟨j,rfl,(mem_filter.mp h).2⟩
  · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
    simpa using h
  rintro ⟨i,u⟩ h
  obtain ⟨j,rfl,hj⟩ := (obstruction_iff A i u).mp h
  exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩

theorem flagDimension (hw : wellFormed [1,n,r] = true) (D : Sized n r) :
    Presentation.fiberDimension (closedEquiv hw D).val = flagDim D.val := by
  rw [closed_dimension,flagDim_eq]
  have he : closedDiagram _ (closedEquiv hw D) = complete hw D :=
    (Monomial.closedEquiv hw).symm_apply_apply _
  rw [he]
  rfl

end FiniteHilbert.Monomial.Quadratic
