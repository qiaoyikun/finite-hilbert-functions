import FiniteHilbert.ModelTable

/-! Each simple root is a primitive scalar for a common model. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] [DecidableEq K] {d n k j : ℕ}
variable {φ : K →+* ℂ} {u v : Fin d → ℂ} {S T : System d K}

open HilbertModality hiding X
open Descent Parameters
variable {hd : 2 ≤ d} {A : Classes (relations d)} {C : Classes (outputs d)}
  {Y : Grid ℂ} {z : ℂ} {L : Subfield ℂ}

theorem ModelTable.equation (h : ModelTable hd A C Y) (k : Subfield ℂ) :
    let Q := polynomial Y
    Q ∈ Polynomial.lifts (moduliField k A).subtype ∧ Q.Monic ∧ Q.Separable ∧
      Q.natDegree = height Y ∧ 0 < height Y ∧ height Y ≤ d ∧ ∀ z, value Y z = Q.eval z := by
  obtain ⟨u,t,rfl,rfl,rfl,ht⟩ := h.first
  dsimp only
  rw [polynomial_packet]
  refine ⟨packet_over (h.over k),distinctProduct_monic _,distinctProduct_separable _,?_,?_,?_,?_⟩
  · rw [packet,height_pack]
  · rw [packet_degree ht.1]
    exact Finset.card_pos.mpr (Marked.all_nonempty (by omega) u)
  · rw [packet,height_pack,rootsAt_degree,distinct,BinaryForms.support]
    exact Finset.card_image_le.trans (by simp)
  intro z
  exact value_pack _ _ _

theorem ModelTable.bijective (h : ModelTable hd A C Y) :
    Set.BijOn (readVector d Y) {z | value Y z = 0} (markings hd A) := by
  obtain ⟨u,t,rfl,rfl,rfl,ht⟩ := h.first
  exact packet_bijective hd ht.1

theorem ModelTable.primitive (h : ModelTable hd A C Y) (k : Subfield ℂ) (hz : value Y z = 0) :
    let M := moduliField k A
    atRoot Y z 0 ≠ 0 ∧
      IntermediateField.adjoin M {z} = IntermediateField.adjoin M (Set.range (readVector d Y z)) := by
  obtain ⟨u,t,rfl,rfl,rfl,ht⟩ := h.first
  refine ⟨(packet_root ht.1 hz).1,?_⟩
  obtain ⟨i,rfl⟩ := (value_packet _ _ _).mp hz
  rw [packet_read ht.1]
  exact packet_adjoin ht.1 (h.over k) i

theorem ModelTable.extension (h : ModelTable hd A C Y) (k : Subfield ℂ) (hz : value Y z = 0) :
    let M := moduliField k A
    let E := IntermediateField.adjoin M {z}
    FiniteDimensional M E ∧ Module.finrank M E ≤ height Y ∧ HasForm E A ∧ HasForm E C := by
  obtain ⟨u,t,rfl,rfl,rfl,ht⟩ := h.first
  exact packet_extension hd k ht.1 (h.over k) hz

theorem ModelTable.rational (h : ModelTable hd A C Y) (k : Subfield ℂ)
    (hl : moduliField k A ≤ L) :
    (∃ z ∈ L, value Y z = 0) ↔ ∃ x ∈ markings hd A, Set.range x ⊆ (L : Set ℂ) := by
  obtain ⟨u,t,rfl,rfl,rfl,ht⟩ := h.first
  rw [markings_eq,marked_iff ht.1 ((h.over k).trans hl)]
  exact ⟨fun ⟨i,hi⟩ ↦ ⟨_,⟨i,rfl⟩,hi⟩,fun ⟨_,⟨i,he⟩,hi⟩ ↦ ⟨i,he.symm ▸ hi⟩⟩

theorem ModelTable.forms (h : ModelTable hd A C Y) (k : Subfield ℂ)
    (hl : moduliField k A ≤ L) (hz : z ∈ L) (he : value Y z = 0) :
    HasForm L A ∧ HasForm L C := by
  obtain ⟨u,t,rfl,rfl,rfl,ht⟩ := h.first
  exact marked_forms hd ht.1 ((h.over k).trans hl) hz he


theorem ModelTable.linear (h : ModelTable hd A C Y) (k : Subfield ℂ) (he : height Y = 1) :
    let M := moduliField k A
    let t := - entry Y 0 0
    t ∈ M ∧ value Y t = 0 ∧ HasForm M A ∧ HasForm M C := by
  obtain ⟨hq,hm,_,hn,_,_,_⟩ := h.equation k
  have hc (j) (hj : j ≤ height Y) : (polynomial Y).coeff j = entry Y 0 j := by
    rw [polynomial,Dense.expand_coeff,if_pos hj]
    rfl
  have h₁ := hm.coeff_natDegree
  rw [hn,hc _ le_rfl,he] at h₁
  have hz : - entry Y 0 0 ∈ moduliField k A := by
    apply Subfield.neg_mem
    rw [← hc 0 (Nat.zero_le _)]
    obtain ⟨a,ha⟩ := (lifts_iff_coeff_lifts _).mp hq 0
    exact ha ▸ a.property
  have hv : value Y (- entry Y 0 0) = 0 := by
    simp [value,he,Finset.sum_range_succ,h₁]
  exact ⟨hz,hv,h.forms k le_rfl hz hv⟩

end FiniteHilbert.Moments
