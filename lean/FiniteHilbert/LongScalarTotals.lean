import FiniteHilbert.LongScalarIncoming
import FiniteHilbert.Cardinality

/-! The entire complex diagram has 2, 3, 5 or continuum many vertices. -/
open HilbertModality hiding X
namespace FiniteHilbert.LongScalar

variable {d e : ℕ}
variable (hd : 2 ≤ d) (hl : d < e)

open BinaryForms Moduli
open scoped ENat

def total (d : ℕ) : Option ℕ :=
  if d ≤ 3 then some d else if d = 4 then some 5 else none

noncomputable def lowerSet : Set (Classes (hilbert d e)) :=
  insert (origin hd hl.le) (monoClass hd hl.le '' ↑(Finset.range (d-2+1)))

theorem mem_lower {A : Classes (hilbert d e)} :
    A ∈ lowerSet hd hl ↔ A = origin hd hl.le ∨ ∃ j ≤ d-2, A = monoClass hd hl.le j := by
  simp [lowerSet,Nat.lt_succ_iff,eq_comm]

theorem lower_card :
    (lowerSet hd hl).encard = ↑d := by
  have hn : origin hd hl.le ∉ monoClass hd hl.le '' ↑(Finset.range (d-2+1)) := by
    rintro ⟨j,hj,h⟩
    exact mono_ne hd hl (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) h
  have hi : Set.InjOn (monoClass hd hl.le) ↑(Finset.range (d-2+1)) :=
    fun _ h _ g ↦ (mono_inj hd hl (Nat.le_of_lt_succ (Finset.mem_range.mp h))
      (Nat.le_of_lt_succ (Finset.mem_range.mp g))).mp
  rw [lowerSet,Set.encard_insert_of_notMem hn,hi.encard_image,Set.encard_coe_eq_coe_finsetCard,
    Finset.card_range,← Nat.cast_succ,show (d-2+1).succ = d by omega]

include hd hl

theorem total_small (hs : d ≤ 3) : ENat.card (Classes (hilbert d e)) = ↑d := by
  have h : Set.univ = lowerSet hd hl := by
    symm
    apply Set.eq_univ_of_forall
    intro A
    rw [mem_lower]
    rcases strata hd hl A with rfl|rfl|⟨j,_,hj,rfl⟩|⟨_,_,hr,hu,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨_,Nat.zero_le _,rfl⟩
    · exact .inr ⟨_,hj,rfl⟩
    have := many_length hu
    omega
  rw [← Set.encard_univ,h,lower_card]


theorem total_four (hs : d = 4) : ENat.card (Classes (hilbert d e)) = 5 := by
  let A := algebra hd hl.le (pair 2 1)
  have h2 : 2 ≤ d-2 := by omega
  have hn : A ∉ lowerSet hd hl := by
    rw [mem_lower]
    rintro (h|⟨j,hj,h⟩)
    · exact algebra_ne hd hl h2 _ h
    exact pair_many le_rfl ((mono_eq hd hl h2 hj).mp h).2
  have hh : Set.univ = insert A (lowerSet hd hl) := by
    symm
    apply Set.eq_univ_of_forall
    intro B
    rw [Set.mem_insert_iff,mem_lower]
    rcases strata hd hl B with rfl|rfl|⟨j,_,hj,rfl⟩|⟨r,u,hr,hu,rfl⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨_,Nat.zero_le _,rfl⟩)
    · exact .inr (.inr ⟨_,hj,rfl⟩)
    have he : r = 2 := le_antisymm (by omega) (many_length hu)
    subst r
    exact .inl (two_unique hd hl h2 hu)
  rw [← Set.encard_univ,hh,Set.encard_insert_of_notMem hn,lower_card,hs]
  rfl

theorem total_large (hs : 5 ≤ d) : Nonempty (Classes (hilbert d e) ≃ ℂ) := by
  haveI := infinite_sources hd hl (by decide : 0 < 1) (by omega)
    (by unfold sourceBound; omega)
  exact infinite_classes_continuum (Infinite.of_injective _ (Subtype.val_injective
    (p := fun A ↦ Arrow A (monoClass hd hl.le 1))))


theorem total_correct :
    match total d with
    | some t => ENat.card (Classes (hilbert d e)) = t
    | none => Nonempty (Classes (hilbert d e) ≃ ℂ) := by
  unfold total
  by_cases h : d ≤ 3
  · rw [if_pos h]
    exact total_small hd hl h
  rw [if_neg h]
  by_cases he : d = 4
  · rw [if_pos he]
    exact total_four hd hl he
  rw [if_neg he]
  exact total_large hd hl (by omega)

end FiniteHilbert.LongScalar
