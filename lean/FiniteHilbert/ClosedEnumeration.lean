import FiniteHilbert.ShiftedExtension
import FiniteHilbert.ShiftedClassification

/-!
# A verified enumeration of the closed orbits for any input list

Recursion adds all standard monomials of one degree at a time. The
last set is equivalent to the set of closed orbits. Incorrectly formed
or nonrealizable input has empty output.
-/

open HilbertModality
namespace FiniteHilbert.Monomial.Enumerate

variable {H : HF} {k : ℕ} {D : Finset (Word (embDim H))}

def prefixes (H : HF) : ℕ → Finset (Finset (Word (embDim H)))
  | 0 => {{0}}
  | k+1 => (prefixes H k).biUnion fun D ↦
      (choices (candidates D k) (coeff H (k+1))).image (fun S ↦ D ∪ S)

theorem prefix_zero (hw : wellFormed H = true) :
    Prefix H 0 ({0} : Finset (Word (embDim H))) := by
  refine ⟨Finset.mem_singleton_self _,?_,?_,?_,?_⟩
  · simp
  · simp
  · intro i j _ w h
    exact (Multiset.singleton_ne_zero i (add_eq_zero.mp (Finset.mem_singleton.mp h)).1).elim
  intro i hi
  have : i = 0 := Nat.eq_zero_of_le_zero hi
  subst i
  rw [layer,Finset.filter_singleton,if_pos (by simp),Finset.card_singleton,coeff_zero hw]

theorem mem_prefixes (hw : wellFormed H = true) :
    D ∈ prefixes H k ↔ Prefix H k D := by
  induction k generalizing D with
  | zero =>
    rw [prefixes,Finset.mem_singleton]
    refine ⟨by rintro rfl; exact prefix_zero hw,fun h ↦ ?_⟩
    ext w
    rw [Finset.mem_singleton]
    exact ⟨fun h' ↦ Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (h.bound _ h')),
      fun he ↦ he ▸ h.unit⟩
  | succ k ih =>
    rw [prefixes,Finset.mem_biUnion]
    constructor
    · rintro ⟨B,hb,h⟩
      obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hs,hc,ht⟩ := mem_choices.mp hs
      exact (ih.mp hb).extend hs hc ht
    intro h
    exact ⟨_,ih.mpr h.initial,Finset.mem_image.mpr ⟨_,h.last,h.split⟩⟩

theorem full_iff :
    Prefix H (lastDegree H) D ↔ Diagram H D ∧ Shifted D := by
  constructor
  · intro h
    refine ⟨⟨h.unit,h.down,fun i ↦ ?_⟩,h.shifted⟩
    by_cases hi : i ≤ lastDegree H
    · exact h.counts i hi
    have he : H.length ≤ i := by unfold lastDegree at hi; omega
    rw [coeff,List.getD_eq_getElem?_getD,List.getElem?_eq_none he]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro w hw
    obtain ⟨hw,he⟩ := Finset.mem_filter.mp hw
    exact hi (he ▸ h.bound _ hw)
  rintro ⟨h,hs⟩
  refine ⟨h.unit,fun _ ↦ h.bound,?_,hs,fun i _ ↦ h.counts i⟩
  intro w hw i hi
  exact h.down {i} _ (by rwa [Multiset.singleton_add,Multiset.cons_erase hi])

def diagrams (H : HF) : Finset (Finset (Word (embDim H))) :=
  if admissibleTest H then prefixes H (lastDegree H) else ∅

theorem mem_diagrams :
    D ∈ diagrams H ↔ Admissible H ∧ Diagram H D ∧ Shifted D := by
  by_cases h : Admissible H
  · rw [diagrams,if_pos (show admissibleTest H = true from h),mem_prefixes h.wellFormed,full_iff,and_iff_right h]
  rw [diagrams,if_neg (show admissibleTest H ≠ true from h)]
  exact iff_of_false (Finset.notMem_empty _) (fun he ↦ h he.1)

noncomputable def classify (H : HF) : ↥(diagrams H) ≃ Closed H where
  toFun D := realize (mem_diagrams.mp D.property).1.wellFormed ⟨D.val,(mem_diagrams.mp D.property).2⟩
  invFun a := ⟨(closedDiagram H a).val,mem_diagrams.mpr
    ⟨(classes_nonempty_iff H).mp ⟨a.val⟩,(closedDiagram H a).property⟩⟩
  left_inv D := Subtype.ext (congrArg (fun a : ShiftedDiagrams H ↦ a.val)
    ((closedEquiv (mem_diagrams.mp D.property).1.wellFormed).left_inv
      ⟨D.val,(mem_diagrams.mp D.property).2⟩))
  right_inv _ := realize_closedDiagram _ _

theorem classify_quotient (D : ↥(diagrams H)) :
    Nonempty ((Poly (embDim H) ⧸ ideal D.val) ≃ₐ[ℂ] (classify H D).val.out.val.carrier) :=
  realize_quotient _ ⟨D.val,(mem_diagrams.mp D.property).2⟩

theorem diagrams_card (H : HF) : (diagrams H).card = Nat.card (Closed H) := by
  rw [← Nat.card_congr (classify H),Nat.card_eq_fintype_card,Fintype.card_coe]

def bound (H : HF) (k : ℕ) :=
  ∏ j ∈ Finset.range k, ((embDim H + j).choose (j+1)).choose (coeff H (j+1))

theorem prefixes_bound (H : HF) (k : ℕ) : (prefixes H k).card ≤ bound H k := by
  induction k with
  | zero => simp [prefixes,bound]
  | succ k ih =>
    rw [prefixes,bound,Finset.prod_range_succ]
    refine Finset.card_biUnion_le.trans ?_
    refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
    rw [← smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro D _
    exact Finset.card_image_le.trans ((choices_bound _ _).trans
      (Nat.choose_le_choose _ (candidates_bound D k)))

theorem closed_bound (H : HF) : Nat.card (Closed H) ≤ bound H (lastDegree H) := by
  rw [← diagrams_card,diagrams]
  split
  · exact prefixes_bound _ _
  exact Nat.zero_le _

end FiniteHilbert.Monomial.Enumerate
