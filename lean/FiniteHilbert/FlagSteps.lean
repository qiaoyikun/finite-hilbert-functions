import FiniteHilbert.FlagCounts

/-!
# First steps down a maximal chain

The maximal elements strictly below x are precisely the immediate
specializations of x. Their strict lower intervals are unchanged
on passing to this subposet.
-/

noncomputable section
namespace FiniteHilbert.Flags

variable {P : Type*} [PartialOrder P] {x : P}

def children (x : P) := {y | y ⋖ x}

theorem max_below (b : Set.Iio x) : IsMax b ↔ b.val ⋖ x := by
  constructor
  · intro hb
    exact ⟨b.property,fun c hc hc' ↦ hb.not_lt (b := ⟨c,hc'⟩) hc⟩
  exact fun h ↦ isMax_iff_forall_not_lt.mpr fun c hc ↦ h.2 (c := c.val) hc c.property

def nextEquiv (x : P) : {b : Set.Iio x | IsMax b} ≃ ↥(children x) where
  toFun b := ⟨b.val.val,(max_below b.val).mp b.property⟩
  invFun y := ⟨⟨y.val,y.property.1⟩,(max_below _).mpr y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def lowerEquiv (b : Set.Iio x) : Set.Iio b ≃o Set.Iio b.val where
  toFun y := ⟨y.val.val,y.property⟩
  invFun y := ⟨⟨y.val,lt_trans y.property b.property⟩,y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem children_empty (h : IsMin x) : children x = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hy ↦ h.not_lt hy.1

theorem empty_below (h : IsMin x) : IsEmpty (Set.Iio x) :=
  ⟨fun b ↦ h.not_lt b.property⟩

theorem nonempty_below (h : ¬ IsMin x) : Nonempty (Set.Iio x) := by
  obtain ⟨b,hb⟩ := not_isMin_iff.mp h
  exact ⟨b,hb⟩

private def emptyFlag (Q : Type*) [PartialOrder Q] [IsEmpty Q] : Flag Q :=
  Flag.ofIsMaxChain ∅ ⟨IsChain.empty,fun _ _ _ ↦ Set.ext fun x ↦ isEmptyElim x⟩

theorem ways_min (h : IsMin x) : ways x = 1 := by
  haveI := empty_below h
  exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun _ _ ↦ Flag.ext (Set.ext fun b ↦ isEmptyElim b)⟩,
    ⟨emptyFlag _⟩⟩

theorem waysAt_min (h : IsMin x) : waysAt 0 x = 1 := by
  haveI := empty_below h
  refine Nat.card_eq_one_iff_unique.mpr ⟨?_,⟨emptyFlag _,?_⟩⟩
  · exact ⟨fun _ _ ↦ Subtype.ext (Flag.ext (Set.ext fun b ↦ isEmptyElim b))⟩
  exact Set.ncard_empty _

variable [Finite P]

theorem waysAt_zero (h : ¬ IsMin x) : waysAt 0 x = 0 := by
  haveI := nonempty_below h
  haveI : IsEmpty (Sized (Set.Iio x) 0) := by
    refine ⟨fun s ↦ ?_⟩
    exact (flag_nonempty s.val).ne_empty ((Set.ncard_eq_zero (Set.toFinite _)).mp s.property)
  exact Nat.card_of_isEmpty

omit [Finite P] in
theorem waysAt_succ_min (h : IsMin x) (d : ℕ) : waysAt (d+1) x = 0 := by
  haveI := empty_below h
  haveI : IsEmpty (Sized (Set.Iio x) (d+1)) := by
    refine ⟨fun s ↦ ?_⟩
    have he : (s.val : Set (Set.Iio x)) = ∅ := by ext b; exact isEmptyElim b
    have h' := s.property
    rw [he,Set.ncard_empty] at h'
    exact (Nat.succ_ne_zero _) h'.symm
  exact Nat.card_of_isEmpty


theorem ways_step (h : ¬ IsMin x) : ways x = total (children x) ways := by
  haveI := nonempty_below h
  rw [ways,flag_count]
  exact total_eq (nextEquiv x) fun b ↦ Nat.card_congr (Flag.map (lowerEquiv b.val))

theorem waysAt_step (x : P) (d : ℕ) : waysAt (d+1) x = total (children x) (waysAt d) := by
  by_cases h : IsMin x
  · rw [waysAt_succ_min h,children_empty h,total_empty]
  haveI := nonempty_below h
  change multiplicity (Set.Iio x) d = _
  rw [multiplicity_sum]
  exact total_eq (nextEquiv x) fun b ↦ Nat.card_congr (sizeEquiv (lowerEquiv b.val) d)

theorem children_nonempty (h : ¬ IsMin x) : (children x).Nonempty := by
  obtain ⟨z,hz⟩ := (Set.toFinite (Set.Iio x)).exists_maximal (not_isMin_iff.mp h)
  exact ⟨z,hz.1,fun y hzy hy ↦ hzy.not_ge (hz.2 hy hzy.le)⟩

end FiniteHilbert.Flags
