import FiniteHilbert.ScalarCells

/-!
# Rigidity of positive monomial labels

For n ≥ 3 only label 1 pairs with every other label. Its unique
singleton pair determines 2. The singleton triples containing 1
then identify consecutive integers successively.
-/
noncomputable section
open HilbertModality
namespace FiniteHilbert.LongScalar.Exact
open scoped Classical
open BinaryForms BinaryForms.Marked Projection
open Parameters Descent

variable {n e f r i j l : ℕ} {k K : Subfield ℂ} {J : Finset ℕ} {js : List ℕ}
variable (he : n+2 < e) (hf : n+2 < f) {x y : vertices k n e}
variable {p : Equiv.Perm ℕ}


def Allowed (n : ℕ) (p : Equiv.Perm ℕ) :=
  p = Equiv.refl ℕ ∨ n = 2 ∧ p = Equiv.swap 1 2

structure Preserves (k K : Subfield ℂ) (p : Equiv.Perm ℕ) : Prop where
  outside : ∀ i, ¬ Valid n i → p i = i
  counts : ∀ J, (cell he k J).encard = (cell hf K (J.image p)).encard

variable {he hf} (h : Preserves he hf k K p)

include h in
theorem Preserves.valid (i : ℕ) : Valid n (p i) ↔ Valid n i := by
  by_cases hi : Valid n i
  · exact iff_of_true (by
      by_contra hn
      exact hn ((p.injective (h.outside _ hn)).symm ▸ hi)) hi
  rw [h.outside _ hi]

theorem consecutive (he : n+2 < e) (k : Subfield ℂ) (hi : 1 < i) (hb : i+1 ≤ n) :
    (cell he k {i,i+1}).encard = 0 := by
  by_contra h
  have hh := (pair_nonzero he k (show Valid n i from ⟨by omega,by omega⟩)
    ⟨by omega,hb⟩ (by omega)).mp h
  exact hi.ne' (Nat.dvd_one.mp (Nat.dvd_add_self_left.mp hh))

include h

theorem Preserves.mate (hn : 1 ≤ n) (hi : Valid n i) (he' : p 1 ≠ i) :
    (cell hf K {p 1,i}).encard ≠ 0 := by
  obtain ⟨a,rfl⟩ := p.surjective i
  have ha := (h.valid a).mp hi
  have hh := pair_nonzero he k (show Valid n 1 from ⟨by decide,hn⟩) ha
    (show 1 < a from lt_of_le_of_ne ha.1 (fun e ↦ he' (congrArg p e)))
  have hg := hh.mpr (one_dvd _)
  rw [h.counts,Finset.image_insert,Finset.image_singleton] at hg
  exact hg

theorem Preserves.one (hn : 3 ≤ n) : p 1 = 1 := by
  obtain ⟨h1,h2⟩ := (h.valid 1).mpr ⟨by decide,by omega⟩
  by_contra hn'
  by_cases hx : p 1 = 2
  · have hm := h.mate (by omega) (show Valid n 3 from ⟨by decide,hn⟩) (by omega)
    rw [hx] at hm
    exact hm (consecutive hf K (by decide : 1 < 2) hn)
  have hm := h.mate (by omega) (show Valid n (p 1 - 1) from ⟨by omega,by omega⟩) (by omega)
  rw [Finset.pair_comm] at hm
  have hc := consecutive hf K (show 1 < p 1 - 1 by omega) (by omega)
  rw [Nat.sub_add_cancel h1] at hc
  exact hm hc

theorem Preserves.fixed (hn : 3 ≤ n) (i : ℕ) : p i = i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : Valid n i
    · have h1 : Valid n 1 := ⟨by decide,by omega⟩
      have hp := (h.valid i).mpr hi
      have hil : i ≤ p i := le_of_not_gt fun ht ↦ ht.ne (p.injective (ih (p i) ht))
      have hi' := hi.1
      have hin := hi.2
      by_cases hsmall : i ≤ 2
      · have ho := h.one hn
        rcases show i = 1 ∨ i = 2 by omega with rfl|rfl
        · exact ho
        have hh := (pair_one he k h1 hi (by decide)).mpr rfl
        rw [h.counts,Finset.image_insert,Finset.image_singleton,ho] at hh
        exact (pair_one hf K h1 hp (by omega)).mp hh
      have hv : Valid n (i-1) := ⟨by omega,by omega⟩
      have hh := (triple_one he k h1 hv hi (by omega) (by omega)).mpr (by omega)
      rw [h.counts,Finset.image_insert,Finset.image_insert,Finset.image_singleton,
        h.one hn,ih (i-1) (by omega)] at hh
      have := (triple_one hf K h1 hv hp (by omega) (by omega)).mp hh
      omega
    exact h.outside i hi

theorem Preserves.allowed : Allowed n p := by
  by_cases hn : 3 ≤ n
  · exact Or.inl (Equiv.ext (h.fixed hn))
  by_cases h2 : n = 2 ∧ p 1 = 2
  · refine Or.inr ⟨h2.1,Equiv.ext fun i ↦ ?_⟩
    rw [Equiv.swap_apply_def]
    have hp := h.valid i
    by_cases hi : Valid n i
    · obtain ⟨x,y⟩ := hp.mpr hi
      obtain ⟨x',y'⟩ := hi
      have he' : p i = p 1 ↔ i = 1 := p.injective.eq_iff
      split_ifs <;> omega
    rw [h.outside i hi]
    unfold Valid at hi
    split_ifs <;> omega
  left
  apply Equiv.ext
  intro i
  change p i = i
  by_cases hi : Valid n i
  · obtain ⟨x,y⟩ := (h.valid i).mpr hi
    obtain ⟨x',y'⟩ := hi
    have hb := (h.valid 1).mpr ⟨by decide,by omega⟩
    have he' : p i = p 1 ↔ i = 1 := p.injective.eq_iff
    unfold Valid at hb
    omega
  exact h.outside i hi

end FiniteHilbert.LongScalar.Exact
