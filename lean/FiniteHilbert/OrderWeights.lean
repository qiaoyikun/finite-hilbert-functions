import FiniteHilbert.OrderRecovery
import FiniteHilbert.IsoCounts

/-!
# Fibrewise sums over actual finite orders

At fixed length the two sizes identify an order. Summing over functions
weights each key by the size of its fibre. Summing isomorphisms over
ordered pairs of functions weights it by the square of this size.
-/

noncomputable section
open HilbertModality FiniteHilbert.Inverse
namespace FiniteHilbert.Symmetry

variable {l : ℕ} {H K : HF}

theorem sum_by_key (l : ℕ) (w : ℕ × ℕ → ℕ) :
    ∑ H ∈ Length.functions l, w (Length.size H) =
      ∑ p ∈ keys l, mult l p * w p := by
  have h : ∀ H ∈ Length.functions l, Length.size H ∈ keys l :=
    fun _ h ↦ Finset.mem_image_of_mem _ h
  rw [← Finset.sum_fiberwise_of_maps_to h (fun H ↦ w (Length.size H))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have e : ∀ H ∈ (Length.functions l).filter (fun H ↦ Length.size H = p),
      w (Length.size H) = w p := fun _ h ↦ congrArg w (Finset.mem_filter.mp h).2
  rw [Finset.sum_congr rfl e, Finset.sum_const, smul_eq_mul]
  rfl

theorem same_key (h : H ∈ Length.functions l) (k : K ∈ Length.functions l) :
    Nonempty (Classes H ≃o Classes K) ↔ Length.size H = Length.size K := by
  obtain ⟨hH,hl⟩ := Length.mem_functions.mp h
  obtain ⟨hK,kl⟩ := Length.mem_functions.mp k
  obtain ⟨r⟩ := (classification_theorem H).1.mp hH
  obtain ⟨s⟩ := (classification_theorem K).1.mp hK
  exact OrderShape.fixed_length r s (.inl (hl.trans kl.symm))

theorem at_key (h : H ∈ Length.functions l) :
    Nat.card (Classes H ≃o Classes H) = 2 ^ bits (Length.size H) := by
  obtain ⟨r⟩ := (classification_theorem H).1.mp (Length.mem_functions.mp h).1
  exact by_counts r

theorem iso_at_key (h : H ∈ Length.functions l) (k : K ∈ Length.functions l) :
    Nat.card (Classes H ≃o Classes K) =
      if Length.size K = Length.size H then 2 ^ bits (Length.size H) else 0 := by
  obtain ⟨r⟩ := (classification_theorem H).1.mp (Length.mem_functions.mp h).1
  obtain ⟨s⟩ := (classification_theorem K).1.mp (Length.mem_functions.mp k).1
  have he := (OrderShape.shape_iff r s).symm.trans (same_key h k)
  rw [number r s,← size r,at_key h,if_congr (he.trans eq_comm) rfl rfl]

/-- Weight of one representative of each order. -/
def distinctTotal (l : ℕ) := ∑ p ∈ keys l, 2 ^ bits p

/-- All order automorphisms, with the Hilbert function specified. -/
def autTotal (l : ℕ) :=
  ∑ H ∈ Length.functions l, Nat.card (Classes H ≃o Classes H)

/-- All order isomorphisms between specified pairs of Hilbert functions. -/
def isoTotal (l : ℕ) :=
  ∑ H ∈ Length.functions l, ∑ K ∈ Length.functions l, Nat.card (Classes H ≃o Classes K)

theorem labelled_total (l : ℕ) :
    ∑ H ∈ Length.functions l, ∑ K ∈ Length.functions l, Nat.card (Labelled H K) =
      autTotal l := by
  refine Finset.sum_congr rfl fun H h ↦ ?_
  obtain ⟨r⟩ := (classification_theorem H).1.mp (Length.mem_functions.mp h).1
  simp [labelled_size r, h, size r]

theorem sum_aut (l : ℕ) :
    autTotal l = ∑ p ∈ keys l, mult l p * 2 ^ bits p := by
  rw [← sum_by_key l (fun p ↦ 2 ^ bits p)]
  exact Finset.sum_congr rfl fun _ h ↦ at_key h

theorem sum_iso (l : ℕ) :
    isoTotal l = ∑ p ∈ keys l, mult l p ^ 2 * 2 ^ bits p := by
  simp_rw [sq, mul_assoc]
  rw [← sum_by_key l (fun p ↦ mult l p * 2 ^ bits p)]
  refine Finset.sum_congr rfl fun H h ↦ ?_
  rw [Finset.sum_congr rfl (fun K k ↦ iso_at_key h k), ← Finset.sum_filter,
    Finset.sum_const, smul_eq_mul]
  rfl

end FiniteHilbert.Symmetry
