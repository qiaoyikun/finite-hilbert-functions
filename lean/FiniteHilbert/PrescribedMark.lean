import FiniteHilbert.ChosenWeight

/-! A rational marking of specified multiplicity and its sharp degree bound. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

open Parameters Descent Moments Polynomial
variable {m n t : ℕ} {L : Subfield ℂ} {hd : 2 ≤ d}

def HasMarkAt (L : Subfield ℂ) (u : Vec d) (m : ℕ) : Prop :=
  ∃ i, mult u i = m ∧ Set.range (Marked.vector u i) ⊆ (L : Set ℂ)

theorem weightDegree_one (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
    (hm : 0 < weightCount u m) : weightDegree L u m = 1 ↔ HasMarkAt L u m := by
  obtain ⟨t,ht,_⟩ := first_table hd u
  obtain ⟨i,hi,he⟩ := optimal_mark ht.1 hL (P := (· = m)) (weightCount_pos.mp hm)
  rw [weightDegree,he.csInf_eq]
  constructor
  · intro h
    obtain ⟨a,ha⟩ := minpoly.natDegree_eq_one_iff.mp h
    refine ⟨i,hi,(sample_mem_iff ht.1 (L := L) (fun x hx ↦ hL (ht.over hd k hx)) i).mp ?_⟩
    rw [← ha]
    exact a.property
  rintro ⟨j,hj,hv⟩
  obtain ⟨hf,hr,hw,_⟩ := marked_realization ht.1 hL j
  have h : (minpoly L (sample u t j)).natDegree = 1 :=
    minpoly.natDegree_eq_one_iff.mpr ⟨⟨_,sample_mem hv t⟩,rfl⟩
  exact le_antisymm ((he.2 ⟨_,hf,hr,j,hj,hw⟩).trans h.le)
    (minpoly.natDegree_pos (sample_integral hL t i))

variable (hd : 2 ≤ d) (k : Subfield ℂ) (u : Vec d) (hk : Available k (distinct u))
variable (F : Vec d → Subfield ℂ)
  (hL : ∀ v, moduliField k ((relationDiagram hd).map v) ≤ F v)
  (hK : ∀ v, F v ≤ coefficientField k v)

include hk hL hK

theorem worst_weight (hm : 0 < weightCount u m) :
    IsGreatest ((fun v ↦ weightDegree (F v) v m) '' {v | SameProfile u v}) (weightBound u m) := by
  constructor
  · obtain ⟨v,hv,hi⟩ := independent_blocks hk
    rw [hv.profile.2] at hm
    exact ⟨v,hv.profile,(hi.at_weight (hL v) (hK v) hm).trans (hv.profile.weightBound_eq m).symm⟩
  rintro _ ⟨v,hv,rfl⟩
  change SameProfile u v at hv
  rw [hv.2] at hm
  exact (weightDegree_bound (hL v) hm).trans (hv.weightBound_eq m).ge

theorem guaranteed_weight (hm : 0 < weightCount u m) :
    (∀ v, SameProfile u v → HasMarkAt (F v) v m) ↔ PairedOrSmall u ∨ weightCount u m = 1 := by
  have hb : weightBound u m = 1 ↔ PairedOrSmall u ∨ weightCount u m = 1 := by
    by_cases hp : PairedOrSmall u
    · simp [weightBound,hp]
      exact hm
    simp [weightBound,hp]
  rw [← hb]
  obtain ⟨⟨v,hv,he⟩,hmax⟩ := worst_weight hd k u hk F hL hK hm
  change SameProfile u v at hv
  constructor
  · intro h
    rw [hv.2] at hm
    exact he.symm.trans ((weightDegree_one (hL v) hm).mpr (h v hv))
  intro h w hw
  rw [hw.2] at hm
  have he : weightDegree (F w) w m ≤ 1 := (hmax ⟨w,hw,rfl⟩).trans h.le
  obtain ⟨t,ht,_⟩ := first_table hd w
  obtain ⟨i,_,hi⟩ := optimal_mark ht.1 (hL w) (P := (· = m)) (weightCount_pos.mp hm)
  apply (weightDegree_one (hL w) hm).mp
  refine le_antisymm he ?_
  rw [weightDegree,hi.csInf_eq]
  exact minpoly.natDegree_pos (sample_integral (hL w) t i)

end FiniteHilbert.BinaryForms
