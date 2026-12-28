import FiniteHilbert.ShiftedChoices
import FiniteHilbert.MonomialRealization
import Mathlib.Data.Sym.Card

/-!
# Extending a shifted diagram by a single degree

Candidates are produced by multiplying the preceding degree by each
letter, then keeping only words whose immediate divisors all survive.
This keeps the search inside the actual shadow of the given diagram.
-/

open HilbertModality
namespace FiniteHilbert.Monomial.Enumerate

variable {n k : ℕ} {D S : Finset (Word n)} {w : Word n} {H : HF}

def layer (D : Finset (Word n)) (k : ℕ) := D.filter (fun w ↦ w.card = k)

theorem mem_layer : w ∈ layer D k ↔ w ∈ D ∧ w.card = k := Finset.mem_filter

def candidates (D : Finset (Word n)) (k : ℕ) : Finset (Word n) :=
  ((layer D k).biUnion fun u ↦ Finset.univ.image fun i : Fin n ↦ {i}+u).filter
    (fun w ↦ ∀ i ∈ w, w.erase i ∈ D)

theorem mem_candidates : w ∈ candidates D k ↔
    w.card = k+1 ∧ ∀ i ∈ w, w.erase i ∈ D := by
  rw [candidates,Finset.mem_filter]
  refine ⟨fun h ↦ ⟨?_,h.2⟩,fun h ↦ ⟨?_,h.2⟩⟩
  · obtain ⟨u,hu,hi⟩ := Finset.mem_biUnion.mp h.1
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
    rw [Multiset.card_add,Multiset.card_singleton,(mem_layer.mp hu).2,add_comm]
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by rw [h.1]; omega))
  exact Finset.mem_biUnion.mpr ⟨w.erase i,mem_layer.mpr ⟨h.2 _ hi,by
    rw [Multiset.card_erase_of_mem hi,h.1,Nat.pred_succ]⟩,
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by rw [Multiset.singleton_add,Multiset.cons_erase hi]⟩⟩

theorem candidates_bound (D : Finset (Word n)) (k : ℕ) :
    (candidates D k).card ≤ (n+k).choose (k+1) := by
  let f : ↥(candidates D k) → Sym (Fin n) (k+1) :=
    fun a ↦ ⟨a.val,(mem_candidates.mp a.property).1⟩
  have hf : Function.Injective f :=
    fun _ _ he ↦ Subtype.ext (congrArg (fun s : Sym (Fin n) (k+1) ↦ (s : Word n)) he)
  have h := Fintype.card_le_of_injective _ hf
  rwa [Fintype.card_coe,Sym.card_sym_eq_choose,Fintype.card_fin,← Nat.add_assoc,
    Nat.add_sub_cancel] at h

structure Prefix (H : HF) (k : ℕ) (D : Finset (Word n)) : Prop where
  unit : 0 ∈ D
  bound : ∀ w ∈ D, w.card ≤ k
  divisors : ∀ w ∈ D, ∀ i ∈ w, w.erase i ∈ D
  shifted : Shifted D
  counts : ∀ i ≤ k, (layer D i).card = coeff H i

theorem Prefix.down (h : Prefix H k D) (u v : Word n) (hv : u+v ∈ D) : v ∈ D := by
  induction u using Multiset.induction_on with
  | empty => simpa using hv
  | cons i u ih =>
    rw [Multiset.cons_add] at hv
    have h' := h.divisors _ hv i (Multiset.mem_cons_self _ _)
    rw [Multiset.erase_cons_head] at h'
    exact ih h'

theorem Prefix.extend (h : Prefix H k D) (hs : S ⊆ candidates D k)
    (hc : S.card = coeff H (k+1)) (ht : Shifted S) : Prefix H (k+1) (D ∪ S) := by
  have hS (w) (hw : w ∈ S) := mem_candidates.mp (hs hw)
  refine ⟨Finset.mem_union_left _ h.unit,?_,?_,?_,?_⟩
  · intro w hw
    exact (Finset.mem_union.mp hw).elim (fun h' ↦ Nat.le_succ_of_le (h.bound _ h'))
      fun h' ↦ (hS _ h').1.le
  · intro w hw i hi
    exact Finset.mem_union_left _ ((Finset.mem_union.mp hw).elim
      (fun h' ↦ h.divisors _ h' i hi) (fun h' ↦ (hS _ h').2 i hi))
  · intro i j hij w hw
    exact Finset.mem_union.mpr ((Finset.mem_union.mp hw).imp
      (h.shifted hij w) (ht hij w))
  intro i hi
  rcases hi.eq_or_lt with rfl|hi
  · have he : layer (D ∪ S) (k+1) = S := by
      ext w
      rw [mem_layer,Finset.mem_union]
      exact ⟨fun h' ↦ h'.1.resolve_left (fun hw ↦ (h.bound w hw).not_gt h'.2.ge),
        fun hw ↦ ⟨.inr hw,(hS w hw).1⟩⟩
    rw [he,hc]
  have he : layer (D ∪ S) i = layer D i := by
    ext w
    rw [mem_layer,mem_layer,Finset.mem_union]
    exact ⟨fun h' ↦ ⟨h'.1.resolve_right (fun hw ↦ hi.ne (h'.2.symm.trans (hS w hw).1)),h'.2⟩,
      fun h' ↦ ⟨.inl h'.1,h'.2⟩⟩
  rw [he,h.counts i (Nat.le_of_lt_succ hi)]

def truncate (D : Finset (Word n)) (k : ℕ) := D.filter (fun w ↦ w.card ≤ k)

theorem Prefix.initial (h : Prefix H (k+1) D) : Prefix H k (truncate D k) := by
  refine ⟨Finset.mem_filter.mpr ⟨h.unit,Nat.zero_le k⟩,
    fun _ hw ↦ (Finset.mem_filter.mp hw).2,?_,?_,?_⟩
  · intro w hw i hi
    obtain ⟨hw,he⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨h.divisors _ hw i hi,by
      rw [Multiset.card_erase_of_mem hi]
      exact (Nat.pred_le _).trans he⟩
  · intro i j hij w hw
    obtain ⟨hw,he⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨h.shifted hij w hw,by
      simpa only [Multiset.card_add,Multiset.card_singleton] using he⟩
  intro i hi
  have he : layer (truncate D k) i = layer D i := by
    ext w
    rw [mem_layer,mem_layer,truncate,Finset.mem_filter]
    exact ⟨fun h' ↦ ⟨h'.1.1,h'.2⟩,fun h' ↦ ⟨⟨h'.1,h'.2.le.trans hi⟩,h'.2⟩⟩
  rw [he,h.counts i (by omega)]

theorem Prefix.last (h : Prefix H (k+1) D) :
    layer D (k+1) ∈ choices (candidates (truncate D k) k) (coeff H (k+1)) := by
  rw [mem_choices]
  refine ⟨?_,h.counts _ le_rfl,?_⟩
  · intro w hw
    obtain ⟨hw,he⟩ := mem_layer.mp hw
    refine mem_candidates.mpr ⟨he,fun i hi ↦ Finset.mem_filter.mpr ⟨h.divisors _ hw i hi,?_⟩⟩
    rw [Multiset.card_erase_of_mem hi,he,Nat.pred_succ]
  intro i j hij w hw
  obtain ⟨hw,he⟩ := mem_layer.mp hw
  exact mem_layer.mpr ⟨h.shifted hij w hw,by
    simpa only [Multiset.card_add,Multiset.card_singleton] using he⟩

theorem Prefix.split (h : Prefix H (k+1) D) : truncate D k ∪ layer D (k+1) = D := by
  ext w
  rw [Finset.mem_union,mem_layer,truncate,Finset.mem_filter]
  exact ⟨fun h' ↦ h'.elim And.left And.left,fun hw ↦ (h.bound w hw).eq_or_lt.elim
    (fun he ↦ Or.inr ⟨hw,he⟩) (fun he ↦ Or.inl ⟨hw,Nat.le_of_lt_succ he⟩)⟩

end FiniteHilbert.Monomial.Enumerate
