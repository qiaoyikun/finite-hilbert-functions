import FiniteHilbert.QuadraticRuns

/-!
# Largest dimensions on the closed quadratic locus

Alternation is the unique way to avoid ties, up to choice of first bit.
-/

open HilbertModality Finset
namespace FiniteHilbert.Monomial.Quadratic

def alt : (n : ℕ) → Bool → Bits n
  | 0, _ => fun _ ↦ false
  | n+1, b => push b (alt n (!b))

variable {n q : ℕ}

theorem run_alt (n : ℕ) (b : Bool) : run b (alt n (!b)) = 0 := by
  cases n
  · rfl
  rw [alt,run_push]
  cases b <;> rfl

theorem ties_alt (n : ℕ) (b : Bool) : ties (alt n b) = 0 := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => rw [alt,ties_push,run_alt,ih,add_zero]

theorem alt_of_ties (u : Bits n) (b : Bool) (ht : ties u = 0) (h : run b u = 0) :
    u = alt n (!b) := by
  induction u using bits_induction generalizing b with
  | nil u => exact Subsingleton.elim _ _
  | step c u ih =>
    rw [ties_push,Nat.add_eq_zero] at ht
    rw [run_push] at h
    have hc : c = !b := Bool.eq_not_iff.mpr (fun he ↦ by simp [he] at h)
    rw [alt,← hc,ih c ht.1 ht.2]

theorem largest_iff (u : Bits n) :
    pairsAcross (runs u) = n.choose 2 ↔ u = alt n false ∨ u = alt n true := by
  rw [← dimension_runs]
  have dim := dimension_formula u
  constructor
  · intro h
    have ht : ties u = 0 := by omega
    cases n with
    | zero => exact .inl (Subsingleton.elim _ _)
    | succ n =>
      have he : push (u 0) (Fin.tail u) = u := Fin.cons_self_tail _
      rw [← he,ties_push,Nat.add_eq_zero] at ht
      have ha : u = alt (n+1) (u 0) := by
        rw [alt,← alt_of_ties _ _ ht.1 ht.2,he]
      cases h0 : u 0
      · exact .inl (h0 ▸ ha)
      exact .inr (h0 ▸ ha)
  rintro (rfl|rfl) <;> rw [ties_alt,add_zero] at dim <;> exact dim

theorem weight_alt (n : ℕ) :
    weight (alt n false) = n^2/4 ∧ weight (alt n true) = (n+1)^2/4 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    constructor
    · rw [alt,weight_push]
      exact ih.2
    rw [alt,weight_push]
    change weight (alt n false) + (n+1) = (n+1+1)^2 / 4
    rw [ih.1,show (n+1+1)^2 = n^2 + 4*(n+1) by ring]
    omega

theorem alt_separate (hn : 2 ≤ n) : n^2/4 < (n+1)^2/4 := by
  rw [show (n+1)^2 = n^2+2*n+1 by ring]
  omega

theorem largest_count (hn : 2 ≤ n) (hq : 0 < q) :
    Nat.card (ClosedAt n q (n.choose 2)) =
      if q = n^2/4 ∨ q = (n+1)^2/4 then 1 else 0 := by
  have he := alt_separate hn
  rw [count_dimension (by omega) hq]
  split
  · rename_i h
    rw [card_eq_one]
    rcases h with rfl|rfl
    · refine ⟨alt n false,eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,(weight_alt n).1,(largest_iff _).mpr (.inl rfl)⟩,?_⟩⟩
      rintro u hu
      obtain ⟨_,hw,hd⟩ := mem_filter.mp hu
      refine ((largest_iff u).mp hd).resolve_right (fun h ↦ ?_)
      rw [h,(weight_alt n).2] at hw
      exact he.ne' hw
    refine ⟨alt n true,eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,(weight_alt n).2,(largest_iff _).mpr (.inr rfl)⟩,?_⟩⟩
    rintro u hu
    obtain ⟨_,hw,hd⟩ := mem_filter.mp hu
    refine ((largest_iff u).mp hd).resolve_left (fun h ↦ ?_)
    rw [h,(weight_alt n).1] at hw
    exact he.ne hw
  rename_i h
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  rintro u _ ⟨rfl,hd⟩
  rcases (largest_iff u).mp hd with rfl|rfl
  · exact h (.inl (weight_alt n).1)
  exact h (.inr (weight_alt n).2)

end FiniteHilbert.Monomial.Quadratic
