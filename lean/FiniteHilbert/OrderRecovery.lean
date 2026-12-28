import FiniteHilbert.OrderSharp
import FiniteHilbert.OrderQuotient

/-!
# Reconstruction at a fixed algebra length

An order is ambiguous if there are at least two distinct Hilbert
functions of this length with that order. A function is recoverable
if its order has no second representative at the same length.
-/

noncomputable section
open HilbertModality HilbertModality.Counts
namespace FiniteHilbert.Inverse

def keys (l : ℕ) := (Length.functions l).image Length.size

def mult (l : ℕ) (p : ℕ × ℕ) := (fibre l p.1 p.2).card

def ambiguous (l : ℕ) := (keys l).filter fun p ↦ 1 < mult l p

def recoverable (l : ℕ) :=
  (Length.functions l).filter fun H ↦ mult l (Length.size H) = 1

theorem mem_keys (l : ℕ) (p : ℕ × ℕ) : p ∈ keys l ↔ 0 < mult l p := by
  rw [keys, Finset.mem_image, mult, Finset.card_pos]
  simp only [fibre, Finset.Nonempty, Finset.mem_filter, Prod.mk.eta]

theorem sum_mult (l : ℕ) : ∑ p ∈ keys l, mult l p = Length.num l := by
  have h : ∀ H ∈ Length.functions l, Length.size H ∈ keys l :=
    fun _ h ↦ Finset.mem_image_of_mem _ h
  simpa [mult, fibre, Length.num] using
    Finset.sum_fiberwise_of_maps_to h (fun _ ↦ (1:ℕ))

theorem in_own_fibre {H : HF} {l : ℕ} (h : H ∈ Length.functions l) :
    H ∈ fibre l (Length.size H).1 (Length.size H).2 := Finset.mem_filter.mpr ⟨h,rfl⟩

theorem mem_recoverable {l : ℕ} {H : HF} (h : H ∈ Length.functions l) :
    H ∈ recoverable l ↔ ∀ K ∈ Length.functions l,
      Nonempty (Classes H ≃o Classes K) → K = H := by
  rw [recoverable,Finset.mem_filter,and_iff_right h]
  constructor
  · intro he K hk e
    apply Finset.card_le_one.mp (le_of_eq he) K _ H (in_own_fibre h)
    exact Finset.mem_filter.mpr ⟨hk,(OrderShape.invariants e.some).1.symm⟩
  intro hu
  obtain ⟨hH,hl⟩ := Length.mem_functions.mp h
  obtain ⟨r⟩ := (classification_theorem H).1.mp hH
  apply le_antisymm
  · apply Finset.card_le_one.mpr
    have u (K : HF) (k : K ∈ fibre l (Length.size H).1 (Length.size H).2) : K = H := by
      obtain ⟨hk,hp⟩ := Finset.mem_filter.mp k
      obtain ⟨hK,kl⟩ := Length.mem_functions.mp hk
      obtain ⟨s⟩ := (classification_theorem K).1.mp hK
      exact hu _ hk ((OrderShape.fixed_length r s (.inl (hl.trans kl.symm))).mpr hp.symm)
    exact fun x hx y hy ↦ (u x hx).trans (u y hy).symm
  exact Finset.card_pos.mpr ⟨H,in_own_fibre h⟩

theorem recovery_partition (l : ℕ) :
    (recoverable l).card + (ambiguous l).card = OrderShape.count l := by
  have he : (recoverable l).image Length.size =
      (keys l).filter (fun p ↦ ¬1 < mult l p) := by
    ext p
    rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨H,h,rfl⟩
      obtain ⟨hk,hp⟩ := Finset.mem_filter.mp h
      exact ⟨Finset.mem_image_of_mem _ hk,by omega⟩
    rintro ⟨hp,hm⟩
    have hn := (mem_keys _ _).mp hp
    obtain ⟨H,h,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨H,Finset.mem_filter.mpr ⟨h,by omega⟩,rfl⟩
  have hi : Set.InjOn Length.size ↑(recoverable l) := by
    intro H h K k eq
    obtain ⟨hh,hm⟩ := Finset.mem_filter.mp h
    obtain ⟨hk,_⟩ := Finset.mem_filter.mp k
    exact Finset.card_le_one.mp (le_of_eq hm) _ (in_own_fibre hh)
      _ (Finset.mem_filter.mpr ⟨hk,eq.symm⟩)
  rw [← Finset.card_image_of_injOn hi,he,ambiguous,add_comm,
    Finset.filter_card_add_filter_neg_card_eq_card,keys,OrderShape.count_pairs]

theorem no_covers {l e : ℕ} (h : (1,e) ∈ keys l) : e = 0 := by
  obtain ⟨H,_,he⟩ := Finset.mem_image.mp h
  have h₁ : Nat.card (Classes H) = 1 := congrArg Prod.fst he
  have hs := (Nat.card_eq_one_iff_unique.mp h₁).1
  haveI : IsEmpty (Edges (Classes H)) :=
    ⟨fun x ↦ x.property.lt.ne (hs.elim _ _)⟩
  exact (show coverCount (Classes H) = e from congrArg Prod.snd he).symm.trans Nat.card_of_isEmpty

theorem ambiguous_iff (l : ℕ) (p : ℕ × ℕ) :
    p ∈ ambiguous l ↔
    ∃ H ∈ Length.functions l, ∃ K ∈ Length.functions l,
      H ≠ K ∧ Length.size H = p ∧ Nonempty (Classes H ≃o Classes K) := by
  rw [ambiguous,Finset.mem_filter,mem_keys, and_iff_right_of_imp (by omega),mult,
    Finset.one_lt_card]
  constructor
  · rintro ⟨H,h,K,k,ne⟩
    obtain ⟨hh,hp⟩ := Finset.mem_filter.mp h
    obtain ⟨hk,kp⟩ := Finset.mem_filter.mp k
    obtain ⟨hH,hl⟩ := Length.mem_functions.mp hh
    obtain ⟨hK,kl⟩ := Length.mem_functions.mp hk
    obtain ⟨r⟩ := (classification_theorem H).1.mp hH
    obtain ⟨s⟩ := (classification_theorem K).1.mp hK
    exact ⟨H,hh,K,hk,ne,hp,(OrderShape.fixed_length r s (.inl (hl.trans kl.symm))).mpr
      (hp.trans kp.symm)⟩
  rintro ⟨H,h,K,k,ne,rfl,⟨q⟩⟩
  exact ⟨H,in_own_fibre h,K,Finset.mem_filter.mpr ⟨k,(OrderShape.invariants q).1.symm⟩,ne⟩

end FiniteHilbert.Inverse
