import FiniteHilbert.MonomialDegree
import FiniteHilbert.RestrictedProducts

/-!
# Realizing an arbitrary diagram, with its marked monomial basis

The companion proves existence for a numerical standard set. Here we
also retain the indexing of every basis element and the product in that
basis. These data are needed for the separation argument.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Monomial

variable {H : HF} {n d e : ℕ} {β : Law d} {D : Finset (Word n)}

namespace Diagram

theorem tail (h : Diagram H D) (i : ℕ) :
    (D.filter fun w ↦ i ≤ w.card).card = (H.drop i).sum := by
  have ht := h.standardSet.tail_card i
  rw [asNat,Finset.filter_image,Finset.card_image_of_injective _
    (Multiset.map_injective Fin.val_injective)] at ht
  simpa only [Multiset.card_map] using ht

theorem bound (h : Diagram H D) {w : Word n} (hw : w ∈ D) : w.card ≤ lastDegree H := by
  by_contra! hn
  have hh := h.tail w.card
  rw [List.drop_eq_nil_of_le (by unfold lastDegree at hn; omega : H.length ≤ w.card),
    List.sum_nil] at hh
  exact (Finset.notMem_empty w) (Finset.card_eq_zero.mp hh ▸ (show w ∈
    D.filter (fun v ↦ w.card ≤ v.card) from Finset.mem_filter.mpr ⟨hw,le_rfl⟩))

def number (h : Diagram H D) : Fin (radicalDim H) ≃ ↥(D.filter fun w ↦ 1 ≤ w.card) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,h.tail,List.drop_one]; rfl)).symm

def label (h : Diagram H D) (i : Fin (radicalDim H)) := (h.number i).val

theorem label_injective (h : Diagram H D) : Function.Injective h.label :=
  Subtype.val_injective.comp h.number.injective

theorem label_iff (h : Diagram H D) (w : Word n) :
    (∃ i, h.label i = w) ↔ w ∈ D ∧ 1 ≤ w.card := by
  constructor
  · rintro ⟨i,rfl⟩
    exact Finset.mem_filter.mp (h.number i).property
  intro hw
  obtain ⟨i,hi⟩ := h.number.surjective ⟨w,Finset.mem_filter.mpr hw⟩
  exact ⟨i,congrArg Subtype.val hi⟩

def law (h : Diagram H D) : Law (radicalDim H) :=
  Words.table (Pi.basisFun ℂ (Fin (radicalDim H))) fun i j k ↦
    if h.label i + h.label j = h.label k then 1 else 0

def table (h : Diagram H D) : Table n (lastDegree H) h.law where
  label := h.label
  injective := h.label_injective
  pos i := (Finset.mem_filter.mp (h.number i).property).2
  bound i := h.bound (Finset.mem_filter.mp (h.number i).property).1
  divisor i u v _ hv he := (h.label_iff v).mpr
    ⟨h.down u v (he.symm ▸ (Finset.mem_filter.mp (h.number i).property).1),
      Multiset.card_pos.mpr hv⟩
  coord i j k := by
    unfold law lawCoordinates
    have he (l : Fin (radicalDim H)) : basisVector l = Pi.basisFun ℂ (Fin (radicalDim H)) l :=
      (Pi.basisFun_apply _ _ _).symm
    simp only [he,Words.table_apply]

theorem diagram_eq (h : Diagram H D) : h.table.diagram = D := by
  ext w
  rw [h.table.mem_diagram]
  change (w = 0 ∨ ∃ i, h.label i = w) ↔ w ∈ D
  rw [h.label_iff]
  exact ⟨fun he ↦ he.elim (fun e ↦ e ▸ h.unit) And.left,fun hw ↦
    or_iff_not_imp_left.mpr fun hn ↦ ⟨hw,Multiset.card_pos.mpr hn⟩⟩

end Diagram

namespace Table

variable (T : Table n e β)

include T in
theorem comm (u v : Vec d) : β u v = β v u := by
  apply Words.comm (Pi.basisFun ℂ (Fin d)) _ u v
  intro i j
  have he (l : Fin d) : (Pi.basisFun ℂ (Fin d)) l = T.mark (T.label l) :=
    (Pi.basisFun_apply _ _ _).trans (T.mark_label l).symm
  rw [he,he,← T.mark_mul _ _ (T.ne_zero i) (T.ne_zero j),add_comm,
    T.mark_mul _ _ (T.ne_zero j) (T.ne_zero i)]

include T in
theorem assoc (u v w : Vec d) : β (β u v) w = β u (β v w) := by
  apply Words.assoc (Pi.basisFun ℂ (Fin d)) _ u v w
  intro i j k
  have he (i : Fin d) : (Pi.basisFun ℂ (Fin d)) i = T.mark (T.label i) :=
    (Pi.basisFun_apply _ _ _).trans (T.mark_label i).symm
  have hp (i j : Fin d) : T.label i + T.label j ≠ 0 :=
    fun h ↦ T.ne_zero i (add_eq_zero.mp h).1
  rw [he,he,he,← T.mark_mul _ _ (T.ne_zero i) (T.ne_zero j),
    ← T.mark_mul _ _ (hp i j) (T.ne_zero k),add_assoc,
    T.mark_mul _ _ (T.ne_zero i) (hp j k),T.mark_mul _ _ (T.ne_zero j) (T.ne_zero k)]

def high (t : ℕ) : Submodule ℂ (Vec d) :=
  Words.layer (Pi.basisFun ℂ (Fin d)) (fun i ↦ (T.label i).card-1) t

theorem high_card (t : ℕ) : finrank ℂ (T.high t) =
    (T.diagram.filter (fun w ↦ t+1 ≤ w.card)).card := by
  rw [high,Words.layer_rank,Nat.card_eq_fintype_card,Fintype.card_subtype,
    diagram,Finset.filter_insert,if_neg (by simp),Finset.filter_image,
    Finset.card_image_of_injective _ T.injective]
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have := T.pos i
  omega

theorem high_iff {v : Vec d} {t : ℕ} :
    v ∈ T.high t ↔ ∀ i, (T.label i).card ≤ t → v i = 0 := by
  constructor
  · intro hv i hi
    have hs : T.high t ≤ LinearMap.ker (LinearMap.proj i) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,(hj : t ≤ (T.label j).card-1),rfl⟩
      have hn : i ≠ j := by
        rintro rfl
        have := T.pos i
        omega
      exact show (Pi.basisFun ℂ (Fin d)) j i = 0 by simp [hn]
    exact hs hv
  intro h
  rw [← (Pi.basisFun ℂ (Fin d)).sum_repr v]
  apply Submodule.sum_mem
  intro i _
  rw [Pi.basisFun_repr]
  by_cases he : (T.label i).card ≤ t
  · rw [h i he,zero_smul]; exact Submodule.zero_mem _
  apply Submodule.smul_mem
  exact Words.word_mem _ _ i (show t ≤ (T.label i).card - 1 by omega)


theorem rank_from_diagram (t : ℕ) :
    finrank ℂ (powerFromOne β t) = (T.diagram.filter (fun w ↦ t+1 ≤ w.card)).card := by
  let B := T.alphabet
  obtain ⟨g,hg⟩ := B.source_mem
  have hr : finrank ℂ (powerFromOne B.source t) = finrank ℂ (powerFromOne β t) := by
    rw [map_powers hg,g.finrank_map_eq]
  rw [← hr,B.powers (fun _ _ _ ↦ B.source_product) (fun _ _ _ ↦ B.degree_step)]
  change finrank ℂ (B.table.high t) = _
  rw [B.table.high_card,T.canonical]

theorem in_locus {α : Law (radicalDim H)} (U : Table n (lastDegree H) α)
    (hw : wellFormed H = true) (hd : Diagram H U.diagram) : α ∈ X H := by
  have hr (t : ℕ) : finrank ℂ (powerFromOne α t) = (H.drop (t+1)).sum :=
    (U.rank_from_diagram t).trans (hd.tail _)
  refine ⟨hw,U.comm,U.assoc,Submodule.finrank_eq_zero.mp ?_,fun t _ ↦ hr t⟩
  rw [hr,List.drop_eq_nil_of_le (by unfold lastDegree; omega : H.length ≤ lastDegree H+1)]
  rfl

end Table

namespace Diagram

def point (h : Diagram H D) (hw : wellFormed H = true) : Locus H :=
  ⟨h.law,h.table.in_locus hw (by rw [h.diagram_eq]; exact h)⟩

theorem quotient (h : Diagram H D) (hw : wellFormed H = true) :
    Nonempty ((Poly n ⧸ ideal D) ≃ₐ[ℂ] (ofLaw (h.point hw)).out.val.carrier) := by
  have he := quotient_of_locus (h.point hw) h.table rfl
  rwa [h.diagram_eq] at he

end Diagram
end FiniteHilbert.Monomial
