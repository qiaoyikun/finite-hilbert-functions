import FiniteHilbert.OrderInverse

/-!
# The number of Hilbert functions having prescribed length and counts

The formulas below avoid forming any coefficient lists. They count
distinct Hilbert functions by the proved absence of repetitions.
-/

open HilbertModality HilbertModality.Counts FiniteHilbert.OrderShape
namespace FiniteHilbert.Inverse

noncomputable def fibre (l v e : ℕ) : Finset HF :=
  (Length.functions l).filter fun H ↦ Length.size H = (v,e)

theorem mem_fibre (H : HF) (l v e : ℕ) :
    H ∈ fibre l v e ↔ H ∈ (solve l v e).map Solution.expand := by
  rw [fibre,Finset.mem_filter,solve_mem]

theorem fibre_card (l v e : ℕ) : (fibre l v e).card = (solve l v e).length := by
  have he : fibre l v e = ((solve l v e).map Solution.expand).toFinset := by
    ext H
    rw [mem_fibre,List.mem_toFinset]
  rw [he, List.toFinset_card_of_nodup (solve_nodup l v e),List.length_map]

theorem solve_of_allowed {l : ℕ} {d : OrderShape} (h : allowed l d) :
    solve l (numbers d).1 (numbers d).2 = solutions l d := by
  obtain ⟨H,r,rfl,rfl⟩ := of_allowed h
  simp only [solve,numbers_row,decode_row r,Prod.mk.eta,if_true]

theorem fibre_of_allowed {l : ℕ} {d : OrderShape} (h : allowed l d) :
    (fibre l (numbers d).1 (numbers d).2).card = (solutions l d).length := by
  rw [fibre_card,solve_of_allowed h]

theorem singleton_count (l : ℕ) : (fibre l 1 0).card =
    if l = 1 then 1 else ordered l + trivialCount l := by
  by_cases hl : 1 ≤ l
  · have ha : allowed l (.chain 1) := .inl ⟨rfl,hl⟩
    rw [show (fibre l 1 0).card = _ from fibre_of_allowed ha]
    simp only [solutions,if_true,singletons]
    split
    · rfl
    rw [List.length_map,fullPairs_length]
  have : l = 0 := by omega
  subst l
  rw [fibre_card]
  change ((fullPairs 0).map fun p ↦ Solution.full p.1 p.2).length = _
  rw [List.length_map,fullPairs_length,if_neg (by decide)]

private theorem extra_length (p : Prop) [Decidable p] (f : Length.Maxima.Pattern)
    (fs : List Length.Maxima.Pattern) :
    (extra p f fs).length = (if p then 1 else 0) + fs.length := by
  by_cases h : p <;> simp [extra,h,Nat.add_comm]

def bonus (l : ℕ) : OrderShape → ℕ
  | .chain n =>
    (if 3 ≤ n ∧ l = n + quadratic n then 1 else 0) +
    (if l = 2*n+1 then 1 else 0) +
    (if n = 3 ∧ 7 ≤ l then 1 else 0) +
    (if n = 3 ∧ l = 9 then 1 else 0) +
    (if n = 7 ∧ l = 16 then 1 else 0)
  | .ladder t => if t = 1 ∧ 12 ≤ l then 1 else 0
  | _ => 0

theorem extra_count (l : ℕ) (d : OrderShape) : (extras l d).length = bonus l d := by
  cases d <;> simp only [extras,bonus,extra_length,List.length_nil,Nat.add_zero,
    Nat.add_assoc]

theorem nontrivial_count {l : ℕ} {d : OrderShape} (h : allowed l d)
    (hd : d ≠ .chain 1) :
    (fibre l (numbers d).1 (numbers d).2).card = bonus l d + 1 := by
  rw [fibre_of_allowed h,solutions,if_neg hd,if_pos h,List.length_map,ordinary,
    List.length_cons,extra_count]

theorem fibre_pos (l v e : ℕ) :
    0 < (fibre l v e).card ↔ ∃ d, allowed l d ∧ numbers d = (v,e) := by
  rw [Finset.card_pos]
  constructor
  · rintro ⟨H,h⟩
    obtain ⟨hf,hp⟩ := Finset.mem_filter.mp h
    obtain ⟨hH,hl⟩ := Length.mem_functions.mp hf
    obtain ⟨r⟩ := (classification_theorem H).1.mp hH
    exact ⟨r.orderShape,hl ▸ allowed_row r,(numbers_row r).trans hp⟩
  rintro ⟨d,h,he⟩
  obtain ⟨H,r,hl,rfl⟩ := of_allowed h
  refine ⟨H,Finset.mem_filter.mpr ⟨?_,(numbers_row r).symm.trans he⟩⟩
  exact Length.mem_functions.mpr ⟨(classification_theorem H).1.mpr ⟨r⟩,hl⟩

theorem fibre_unique_shape {l : ℕ} {d f : OrderShape} (h : allowed l d)
    (k : allowed l f) (he : numbers d = numbers f) : d = f := by
  obtain ⟨H,r,hl,rfl⟩ := of_allowed h
  obtain ⟨K,s,kl,rfl⟩ := of_allowed k
  rw [numbers_row, numbers_row] at he
  exact (shape_iff r s).mp ((fixed_length r s (.inl (hl.trans kl.symm))).mpr he)

theorem count_for {l v e : ℕ} {d : OrderShape} (h : allowed l d)
    (he : numbers d = (v,e)) (hv : v ≠ 1) :
    (fibre l v e).card = bonus l d + 1 := by
  have hd : d ≠ .chain 1 := by rintro rfl; exact hv (congrArg Prod.fst he.symm)
  simpa only [he] using nontrivial_count h hd

end FiniteHilbert.Inverse
