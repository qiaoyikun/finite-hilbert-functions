import FiniteHilbert.MonomialQuotient
import HilbertModality.MonomialIdeal

/-!
# Standard monomials in each degree

The counts use the original radical layers, including the degree-zero
unit. We give the standard set both in n variables and in the companion's
convention of using multisets of natural numbers.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Monomial

variable {n d e : ℕ} {β : Law d} {H : HF}

structure Diagram (H : HF) (D : Finset (Word n)) : Prop where
  unit : 0 ∈ D
  down : ∀ u v, u+v ∈ D → v ∈ D
  counts : ∀ i, (D.filter (fun w ↦ w.card = i)).card = coeff H i

namespace Table
variable (T : Table n e β)

def alphabet : Alphabet n e β where
  read := T.mark
  empty := T.mark_zero (fun ⟨i,h⟩ ↦ T.ne_zero i h)
  mul := T.mark_mul
  cutoff w h := T.mark_zero (by
    rintro ⟨i,rfl⟩
    exact h.not_ge (T.bound i))
  spans := by
    rw [← (Pi.basisFun ℂ (Fin d)).span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨_,(T.mark_label i).trans (Pi.basisFun_apply ℂ (Fin d) i).symm⟩

theorem standard_iff (w : Word n) : T.alphabet.standard w ↔ ∃ i, T.label i = w := by
  constructor
  · intro h
    by_contra hn
    exact T.alphabet.nonzero h (T.mark_zero hn)
  rintro ⟨i,rfl⟩ h
  have hs : T.alphabet.later (T.label i) ≤ LinearMap.ker (LinearMap.proj i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    show T.mark w i = 0
    exact if_neg (fun he ↦ ne_of_lt hw (congrArg (weight e) he.symm))
  have hh : T.mark (T.label i) i = 0 := hs h
  simp [mark] at hh

theorem canonical : T.alphabet.table.diagram = T.diagram := by
  ext w
  rw [mem_diagram,mem_diagram,← T.standard_iff, T.alphabet.word_iff]
  rfl

end Table

namespace Alphabet

variable {α : Law (radicalDim H)} (A : Alphabet n (lastDegree H) α)

theorem ranks (h : α ∈ X H) (t : ℕ) :
    ({i | t ≤ A.depth i} : Finset (Fin (radicalDim H))).card = (H.drop (t+1)).sum := by
  by_cases ht : t ≤ lastDegree H
  · have hh := (lawOrbit_subset_X h A.source_mem).2.2.2.2 t ht
    rw [A.powers (fun _ _ _ ↦ A.source_product) (fun _ _ _ ↦ A.degree_step) t,
      Words.layer_rank,Nat.card_eq_fintype_card,Fintype.card_subtype] at hh
    exact hh
  rw [List.drop_eq_nil_of_le (by unfold lastDegree at ht; omega : H.length ≤ t+1),
    List.sum_nil,Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  have := (Finset.mem_filter.mp hi).2
  have := A.word_degree i
  unfold depth at *
  omega

theorem degree_counts (h : α ∈ X H) (t : ℕ) :
    ({i | A.depth i = t} : Finset (Fin (radicalDim H))).card = coeff H (t+1) := by
  have he := (Finset.univ.filter fun i ↦ t ≤ A.depth i).filter_card_add_filter_neg_card_eq_card
    (fun i ↦ A.depth i = t)
  rw [Finset.filter_filter,Finset.filter_filter,A.ranks h,drop_sum_eq] at he
  have e₁ : (fun i ↦ t ≤ A.depth i ∧ A.depth i = t) = (fun i ↦ A.depth i = t) := by
    funext i; apply propext; omega
  have e₂ : (fun i ↦ t ≤ A.depth i ∧ ¬ A.depth i = t) = (fun i ↦ t+1 ≤ A.depth i) := by
    funext i; apply propext; omega
  simp only [e₁,e₂,A.ranks h] at he
  omega

theorem diagram (h : α ∈ X H) : Diagram H A.table.diagram := by
  refine ⟨A.table.zero_mem,fun _ _ ↦ A.table.down,?_⟩
  rintro (_|t)
  · have he : A.table.diagram.filter (fun w ↦ w.card = 0) = {0} := by
      ext w
      simp [Multiset.card_eq_zero]
      exact fun hw ↦ hw ▸ A.table.zero_mem
    rw [he,Finset.card_singleton,coeff_zero h.1]
  rw [Table.diagram,Finset.filter_insert,if_neg (by simp),Finset.filter_image,
    Finset.card_image_of_injective _ A.table.injective,← A.degree_counts h t]
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  change (A.word i).card = t+1 ↔ (A.word i).card-1 = t
  have := A.word_pos i
  omega

end Alphabet


theorem Table.isDiagram {α : Law (radicalDim H)} (T : Table n (lastDegree H) α)
    (h : α ∈ X H) : Diagram H T.diagram := by
  rw [← T.canonical]
  exact T.alphabet.diagram h

def asNat (D : Finset (Word n)) : Finset (Multiset ℕ) :=
  D.image (Multiset.map Fin.val)

variable {D : Finset (Word n)}

theorem asNat_bounded (D : Finset (Word n)) (w : Multiset ℕ) (hw : w ∈ asNat D) :
    ∀ i ∈ w, i < n := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hw
  intro j hj
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hj
  exact i.isLt

theorem Diagram.standardSet (h : Diagram H D) : StandardSet H (asNat D) := by
  refine ⟨Finset.mem_image.mpr ⟨0,h.unit,rfl⟩,?_,?_⟩
  · intro a b hab
    have ha : ∀ i ∈ a, i < n := fun i hi ↦
      asNat_bounded _ _ hab i (Multiset.mem_add.mpr (.inl hi))
    let v := (MonomialIdeal.exponent n a).toMultiset
    have hv : v.map Fin.val = a := MonomialIdeal.word_exponent a ha
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hab
    have hle : v ≤ u := (Multiset.map_le_map_iff Fin.val_injective).mp
      (by rw [he,hv]; exact Multiset.le_iff_exists_add.mpr ⟨b,rfl⟩)
    obtain ⟨c,rfl⟩ := Multiset.le_iff_exists_add.mp hle
    exact Finset.mem_image.mpr ⟨v,h.down _ _ (by rwa [add_comm]),hv⟩
  intro i
  rw [asNat,Finset.filter_image,Finset.card_image_of_injective _
    (Multiset.map_injective Fin.val_injective)]
  simpa only [Multiset.card_map] using h.counts i

theorem quotient_of_locus (b : Locus H) (T : Table n (lastDegree H) b.val)
    {a : Classes H} (h : ofLaw b = a) :
    Nonempty ((Poly n ⧸ ideal T.diagram) ≃ₐ[ℂ] a.out.val.carrier) := by
  obtain ⟨A,_,hm⟩ := (lawRealization H).2.1 b.val b.property
  obtain ⟨f⟩ := T.polynomial_quotient hm
  obtain ⟨g⟩ := (isomorphic_iff_lawOrbit (rep_models a) hm).mpr ((eq_ofLaw_iff a b).mp h.symm)
  exact ⟨f.trans g.symm⟩

end FiniteHilbert.Monomial
