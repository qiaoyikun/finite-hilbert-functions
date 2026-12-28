import FiniteHilbert.OrderCounts
import Mathlib.Order.Preorder.Chain
import Mathlib.Data.Set.Card

/-!
# A maximal chain decomposes at its greatest member

We use Mathlib's Flag, an inclusion-maximal chain of a poset.
Removing the greatest element leaves a flag of its strict lower
interval. This partition only needs well-founded strict ascent.
-/

noncomputable section
namespace FiniteHilbert.Flags

variable {P : Type*} [PartialOrder P] {x : P}

theorem flag_nonempty [Nonempty P] (s : Flag P) : (s : Set P).Nonempty := by
  by_contra h
  let a := Classical.arbitrary P
  exact h ⟨a,Flag.mem_iff_forall_le_or_ge.mpr fun b hb ↦ (h ⟨b,hb⟩).elim⟩

theorem has_top [Nonempty P] [WellFoundedGT P] (s : Flag P) :
    ∃ a ∈ s, IsMax a := by
  obtain ⟨a,ha,hm⟩ := wellFounded_gt.has_min _ (flag_nonempty s)
  have hi : ∀ b ∈ s, b ≤ a := by
    intro b hb
    rcases s.le_or_le hb ha with h|h
    · exact h
    exact h.eq_or_lt.resolve_right (hm b hb) |>.ge
  refine ⟨a,ha,fun b hab ↦ hi b (Flag.mem_iff_forall_le_or_ge.mpr fun c hc ↦ ?_)⟩
  exact Or.inr ((hi c hc).trans hab)

/-- A chain containing x restricts to a maximal chain strictly below x. -/
def lower (s : Flag P) (hx : x ∈ s) : Flag (Set.Iio x) := by
  refine Flag.ofIsMaxChain {b : Set.Iio x | b.val ∈ s} ⟨?_,?_⟩
  · intro u hu v hv _
    exact s.le_or_le hu hv
  intro T hT hs
  refine Set.Subset.antisymm hs fun b hb ↦ ?_
  change b.val ∈ s
  apply Flag.mem_iff_forall_le_or_ge.mpr
  intro c hc
  by_cases h : c < x
  · exact hT.total hb (hs (show (⟨c,h⟩ : Set.Iio x) ∈ _ from hc))
  have hxc : x ≤ c := by
    rcases s.le_or_le hx hc with he|he
    · exact he
    exact (he.eq_or_lt.resolve_right h).ge
  exact Or.inl (b.property.le.trans hxc)


def attach (hx : IsMax x) (t : Flag (Set.Iio x)) : Flag P := by
  refine Flag.ofIsMaxChain (insert x (Subtype.val '' (t : Set (Set.Iio x)))) ⟨?_,?_⟩
  · apply IsChain.insert
    · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _
      exact t.le_or_le ha hb
    rintro _ ⟨b,_,rfl⟩ _
    exact Or.inr b.property.le
  intro T hT ht
  refine Set.Subset.antisymm ht fun b hb ↦ ?_
  have hb' : b ≤ x := (hT.total hb (ht (Set.mem_insert x _))).elim id (fun he ↦ hx he)
  rcases hb'.eq_or_lt with he|he
  · exact Or.inl he
  refine Or.inr ⟨⟨b,he⟩,Flag.mem_iff_forall_le_or_ge.mpr ?_,rfl⟩
  exact fun y hy ↦ hT.total hb (ht (Or.inr ⟨y,hy,rfl⟩))

theorem attach_top (hx : IsMax x) (t : Flag (Set.Iio x)) : x ∈ attach hx t :=
  Set.mem_insert _ _

theorem mem_attach (hx : IsMax x) (t : Flag (Set.Iio x)) (b : Set.Iio x) :
    b.val ∈ attach hx t ↔ b ∈ t := by
  constructor
  · rintro (h|⟨y,hy,he⟩)
    · exact (b.property.ne h).elim
    exact (Subtype.ext he : y = b) ▸ hy
  exact fun h ↦ Or.inr ⟨b,h,rfl⟩

theorem attach_lower (s : Flag P) (hx : IsMax x) (hs : x ∈ s) :
    attach hx (lower s hs) = s := by
  apply Flag.ext
  exact (attach hx (lower s hs)).maxChain.2 s.chain_le (by
    rintro b (h|⟨c,hc,rfl⟩)
    · exact h.symm ▸ hs
    exact hc)

/-- All maximal chains, partitioned by their unique maximal member. -/
def decompose (P : Type*) [PartialOrder P] [Nonempty P] [WellFoundedGT P] :
    (Σ x : {x : P // IsMax x}, Flag (Set.Iio x.val)) ≃ Flag P := by
  refine Equiv.ofBijective (fun p ↦ attach p.1.property p.2) ⟨?_,?_⟩
  · rintro ⟨⟨x,hx⟩,s⟩ ⟨⟨y,hy⟩,t⟩ he
    change attach hx s = attach hy t at he
    have hxy : x = y := by
      have hm := attach_top hx s
      rw [he] at hm
      exact ((attach hy t).le_or_le hm (attach_top hy t)).elim
        hx.eq_of_le (fun h ↦ (hy.eq_of_le h).symm)
    subst y
    have hst : s = t := by
      apply Flag.ext
      ext b
      exact (mem_attach hx s b).symm.trans (he ▸ (mem_attach hx t b))
    subst t
    rfl
  intro s
  obtain ⟨x,hs,hx⟩ := has_top s
  exact ⟨⟨⟨x,hx⟩,lower s hs⟩,attach_lower s hx hs⟩


theorem attach_size (hx : IsMax x) (t : Flag (Set.Iio x)) (ht : (t : Set (Set.Iio x)).Finite) :
    (attach hx t : Set P).ncard = (t : Set (Set.Iio x)).ncard + 1 := by
  have hn : x ∉ Subtype.val '' (t : Set (Set.Iio x)) := by
    rintro ⟨b,_,hb⟩
    exact b.property.ne hb
  exact (Set.ncard_insert_of_notMem hn (ht.image _)).trans
    (congrArg (· + 1) (Set.ncard_image_of_injective _ Subtype.val_injective))

end FiniteHilbert.Flags
