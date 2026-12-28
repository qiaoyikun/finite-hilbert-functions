import FiniteHilbert.MarkedCovers
import FiniteHilbert.LongScalarTargetList

/-! Proper specialization in either diagram is a cover or ends at the pure power. -/
noncomputable section
open HilbertModality hiding X
open Polynomial
namespace FiniteHilbert.BinaryForms.Marked

variable {d n e r l j : ℕ} {u : Vec r} {v : Vec d} {a : ℂ}

open FiniteHilbert.LongScalar
variable {H : HF} (D : Diagram H d) (he : n+2 < e)

variable (hn : n < d) {x y : Punctured he}

variable {A B : Classes H}

theorem terminal_order (hd : 0 < d) :
    B ≤ A ↔ A = B ∨ B = D.one ∨ B ⋖ A := by
  refine ⟨fun h ↦ ?_,?_⟩
  · obtain ⟨u,rfl⟩ := D.onto A
    obtain ⟨v,rfl⟩ := D.onto B
    rcases (D.order u v).mp h with he|hv|⟨hv,ho⟩
    · exact Or.inl he
    · exact Or.inr (.inl ((D.one_iff hd _).mpr hv))
    have := distinct_pos hd u
    rcases (by omega : distinct u = 1 ∨ distinct u = 2 ∨ 3 ≤ distinct u) with hu|hu|hu
    · exact Or.inl (le_antisymm (((D.one_iff hd _).mpr hu).trans_le (D.bot hd _)) h)
    · exact Or.inl (le_antisymm ((D.order _ _).mpr (.inr (.inr ⟨hu,ho.symm⟩))) h)
    exact Or.inr (.inr ((D.arrow _ _).mpr (.inr ⟨hu,hv,ho⟩)))
  rintro (rfl|rfl|hc)
  · exact le_rfl
  · exact D.bot hd _
  exact hc.le

def base (he : n+2 < e) : Punctured he := ⟨_,mono_ne (lower n) he (Nat.zero_le _)⟩

theorem base_le (x : Punctured he) : base he ≤ x := by
  obtain ⟨_,ht⟩ := has_tag (lower n) he x.val
  exact ht.order.mpr (.inl (.inr ⟨x.property,rfl⟩))

theorem affine_order (x y : Punctured he) :
    y ≤ x ↔ x = y ∨ y = base he ∨ y ⋖ x := by
  obtain ⟨_,ht⟩ := has_tag (lower n) he x.val
  change y.val ≤ x.val ↔ _
  rw [ht.order, punctured_cover]
  simp only [x.property,y.property,true_and,ne_eq,not_false_eq_true,or_false,or_assoc]
  simp only [Subtype.ext_iff,base]



theorem map_cover {x y : Punctured he} (h : y ⋖ x) :
    forget D he hn y ⋖ forget D he hn x :=
  (lift_cover D he hn x _).mpr ⟨_,h,rfl⟩

theorem map_base : forget D he hn (base he) = D.one :=
  forget_constant D he hn rfl

theorem monotone : Monotone (forget D he hn) := by
  intro y x h
  rcases (affine_order he x y).mp h with rfl|rfl|hc
  · exact le_rfl
  · rw [map_base]
    exact D.bot (by omega) _
  exact (map_cover D he hn hc).le

theorem lift_le (x : Punctured he) (B : Classes H) :
    B ≤ forget D he hn x ↔ ∃ y : Punctured he, y ≤ x ∧ forget D he hn y = B := by
  refine ⟨fun h ↦ ?_,?_⟩
  · rcases (terminal_order D (by omega) (A := forget D he hn x)).mp h with rfl|rfl|h'
    · exact ⟨x,le_rfl,rfl⟩
    · exact ⟨_,base_le he x,map_base D he hn⟩
    obtain ⟨y,hy,he⟩ := (lift_cover D he hn _ _).mp h'
    exact ⟨y,hy.le,he⟩
  rintro ⟨y,h,rfl⟩
  exact monotone D he hn h

theorem lower_image : IsLowerSet (Set.range (forget D he hn)) := by
  rintro _ B h ⟨x,rfl⟩
  obtain ⟨y,_,hy⟩ := (lift_le D he hn _ _).mp h
  exact ⟨y,hy⟩

end FiniteHilbert.BinaryForms.Marked
