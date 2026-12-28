import FiniteHilbert.OrderException
import FiniteHilbert.OrderList

/-!
# Counting geometric specialization orders without labels

Quotient the finite Hilbert functions by isomorphism of their actual
orders of classes. The maps from this quotient to the list of shapes
and to the set of distinct count pairs are both bijective.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.OrderShape

def same (S : Finset HF) : Setoid ↥S where
  r A B := Nonempty (Classes A.val ≃o Classes B.val)
  iseqv := {
    refl := fun _ ↦ ⟨OrderIso.refl _⟩
    symm := fun ⟨q⟩ ↦ ⟨q.symm⟩
    trans := fun ⟨q⟩ ⟨p⟩ ↦ ⟨q.trans p⟩ }

/-- A complete invariant gives a bijection on distinct order types. -/
def equivalence {α : Type*} [DecidableEq α] (S : Finset HF) (f : HF → α)
    (h : ∀ H ∈ S, ∀ K ∈ S, Nonempty (Classes H ≃o Classes K) ↔ f H = f K) :
    Quotient (same S) ≃ ↥(S.image f) := by
  let F : ↥S → ↥(S.image f) :=
    fun a ↦ ⟨f a.val, Finset.mem_image_of_mem f a.property⟩
  let g := Quotient.lift (s := same S) F
    (fun a b e ↦ Subtype.ext ((h _ a.property _ b.property).mp e))
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b e
    exact Quotient.sound ((h _ a.property _ b.property).mpr (congrArg Subtype.val e))
  · rintro ⟨u, hu⟩
    obtain ⟨H,hH,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨Quotient.mk _ ⟨H,hH⟩,rfl⟩

def intrinsic (H : HF) : OrderShape :=
  identify (Length.size H).1 (Length.size H).2 (chains H)

theorem intrinsic_iff {H K : HF} (h : Nonempty (Classes H) ∧ Finite (Classes H))
    (k : Nonempty (Classes K) ∧ Finite (Classes K)) :
    Nonempty (Classes H ≃o Classes K) ↔ intrinsic H = intrinsic K := by
  obtain ⟨r⟩ := (classification_theorem H).1.mp h
  obtain ⟨s⟩ := (classification_theorem K).1.mp k
  rw [intrinsic, intrinsic, recover r, recover s, shape_iff r s]

theorem image_orders (l : ℕ) :
    (Length.functions l).image intrinsic = (orders l).toFinset := by
  ext d
  rw [Finset.mem_image, List.mem_toFinset, mem_orders]
  constructor
  · rintro ⟨H,hH,rfl⟩
    obtain ⟨h,hl⟩ := Length.mem_functions.mp hH
    obtain ⟨r⟩ := (classification_theorem H).1.mp h
    exact ⟨H,r,hl,(recover r).symm⟩
  rintro ⟨H,r,hl,rfl⟩
  exact ⟨H,Length.mem_functions.mpr ⟨(classification_theorem H).1.mpr ⟨r⟩,hl⟩,recover r⟩

abbrev Types (l : ℕ) := Quotient (same (Length.functions l))

def listEquiv (l : ℕ) : Types l ≃ ↥(orders l).toFinset := by
  rw [← image_orders]
  exact equivalence _ _ fun _ h _ k ↦
    intrinsic_iff (Length.mem_functions.mp h).1 (Length.mem_functions.mp k).1

def pairEquiv (l : ℕ) : Types l ≃ ↥((Length.functions l).image Length.size) := by
  apply equivalence
  intro H h K k
  obtain ⟨h',hl⟩ := Length.mem_functions.mp h
  obtain ⟨k',kl⟩ := Length.mem_functions.mp k
  obtain ⟨r⟩ := (classification_theorem H).1.mp h'
  obtain ⟨s⟩ := (classification_theorem K).1.mp k'
  exact fixed_length r s (.inl (hl.trans kl.symm))

theorem count_types (l : ℕ) : Nat.card (Types l) = count l := by
  rw [Nat.card_congr (listEquiv l),Nat.card_eq_fintype_card,Fintype.card_coe,
    List.toFinset_card_of_nodup (orders_nodup l),length_orders]

theorem count_pairs (l : ℕ) :
    ((Length.functions l).image Length.size).card = count l := by
  rw [← count_types, Nat.card_congr (pairEquiv l),Nat.card_eq_fintype_card,Fintype.card_coe]

/-- Theorem 7.2 in the notation of the paper. -/
theorem number_of_orders (l : ℕ) (h : 16 ≤ l) :
    Nat.card (Types l) = l + (l+1)/4 + (if l%2 = 0 then 1 else 0) +
      (if l%6 = 2 ∨ l%6 = 4 then 1 else 0) := by
  rw [count_types, count_formula l h]
  omega

theorem shift (l : ℕ) (h : 16 ≤ l) :
    Nat.card (Types (l+12)) = Nat.card (Types l) + 15 := by
  rw [count_types,count_types,count_shift _ h]

end FiniteHilbert.OrderShape
