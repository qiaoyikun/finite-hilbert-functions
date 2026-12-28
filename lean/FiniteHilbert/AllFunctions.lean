import FiniteHilbert.Length
import HilbertModality.CountAtMostOne

noncomputable section
open HilbertModality HilbertModality.Counts
namespace FiniteHilbert.Length


/-- Positive compositions with at most d parts. -/
def compositions : ℕ → ℕ → Finset HF
  | 0,l => if l = 0 then {[]} else ∅
  | d+1,l => if l = 0 then {[]} else
    (Finset.Icc 1 l).biUnion fun i ↦ (compositions d (l-i)).image (List.cons i)

theorem mem_compositions (d l : ℕ) (H : HF) :
    H ∈ compositions d l ↔ H.length ≤ d ∧ (∀ i ∈ H, 0 < i) ∧ H.sum = l := by
  induction d generalizing H l with
  | zero =>
    rw [compositions]
    split <;> cases H <;> simp_all
    omega
  | succ d ih =>
    rw [compositions]
    cases H with
    | nil =>
      split
      · simp_all
      simp_all [Finset.mem_biUnion,Finset.mem_image,eq_comm]
    | cons i H =>
      by_cases hl : l = 0
      · subst l
        simp
        omega
      rw [if_neg hl,Finset.mem_biUnion]
      simp only [Finset.mem_Icc,Finset.mem_image,ih,List.cons.injEq,List.length_cons,
        List.forall_mem_cons,List.sum_cons]
      constructor
      · rintro ⟨j,⟨hj,hu⟩,L,⟨hd,hp,hs⟩,rfl,rfl⟩
        exact ⟨by omega,⟨hj,hp⟩,by omega⟩
      rintro ⟨hd,⟨hi,hp⟩,hs⟩
      exact ⟨i,⟨hi,by omega⟩,H,⟨by omega,hp,by omega⟩,rfl,rfl⟩

/-- A finite enumeration of all admissible functions. -/
def admissible (l : ℕ) : Finset HF :=
  if l = 0 then ∅ else
    ((compositions (l-1) (l-1)).image (List.cons 1)).filter (fun H ↦ admissibleTest H)

theorem mem_admissible {l : ℕ} {H : HF} :
    H ∈ admissible l ↔ Admissible H ∧ H.sum = l := by
  constructor
  · rw [admissible]
    split
    · simp
    rw [Finset.mem_filter]
    rintro ⟨hh,ha⟩
    obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp hh
    have := (mem_compositions _ _ _).mp hL
    exact ⟨ha,by rw [List.sum_cons];omega⟩
  rintro ⟨ha,hl⟩
  have hw := (Bool.and_eq_true_iff.mp ha).1
  cases H with
  | nil => simp [wellFormed] at hw
  | cons i H =>
    simp only [wellFormed,List.head?_cons,List.tail_cons,Bool.and_eq_true_iff,beq_iff_eq,
      Option.some.injEq,List.all_eq_true,decide_eq_true_eq] at hw
    obtain ⟨rfl,hp⟩ := hw
    rw [List.sum_cons] at hl
    rw [admissible,if_neg (by omega),Finset.mem_filter]
    refine ⟨Finset.mem_image.mpr ⟨H,?_,rfl⟩,ha⟩
    have hd := List.length_le_sum_of_one_le H hp
    exact (mem_compositions _ _ _).mpr ⟨by omega,hp,by omega⟩

def denominator (l : ℕ) := (admissible l).card

theorem finite_subset (l : ℕ) : functions l ⊆ admissible l := by
  intro H hh
  obtain ⟨h,hl⟩ := mem_functions.mp hh
  exact mem_admissible.mpr ⟨(classes_nonempty_iff H).mp h.1,hl⟩

theorem denominator_eq (l : ℕ) :
    denominator l = {H : HF | Nonempty (Classes H) ∧ H.sum = l}.ncard := by
  rw [denominator,← Set.ncard_coe_Finset]
  congr 1
  ext H
  rw [Finset.mem_coe,mem_admissible,Set.mem_setOf_eq,classes_nonempty_iff]

theorem num_ncard (l : ℕ) :
    num l = {H : HF | (Nonempty (Classes H) ∧ Finite (Classes H)) ∧ H.sum = l}.ncard := by
  rw [num,← Set.ncard_coe_Finset]
  congr 1
  exact Set.ext fun _ ↦ mem_functions

/-- At length seven the first infinite case already occurs. -/
theorem seven_infinite : Nonempty (Classes [1,4,2] ≃ ℂ) :=
  off_list (by unfold Admissible;decide) (fun h ↦ (show ¬ FiniteTemplate [1,4,2] by
    unfold FiniteTemplate;decide)
    (finiteTemplate_of_shape h))


theorem all_small {l : ℕ} (hl : l ≤ 6) : functions l = admissible l := by
  apply Finset.eq_of_subset_of_card_le (finite_subset l)
  change denominator l ≤ num l
  rw [num_eq,numFinite,small_ordered (by omega)]
  interval_cases l <;> decide

end FiniteHilbert.Length
