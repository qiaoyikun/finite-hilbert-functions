import FiniteHilbert.OrderLengths

/-!
# Enumerating distinct finite Hasse orders at a given length

The two unbounded lists contain only chain and triangle constructors.
All other contributions are optional singletons.
-/

namespace FiniteHilbert.OrderShape

private def regular (l : ℕ) : List OrderShape :=
  (List.range ((l-3) + min l 1)).map (fun i ↦ .chain (i+1)) ++
  (List.range ((l-7)/4)).map (fun i ↦ .triangle (i+2))

private theorem regular_nodup (l : ℕ) : (regular l).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_range.map (by intro i j; simp),
    List.nodup_range.map (by intro i j; simp), ?_⟩
  simp [List.disjoint_iff_ne]

private def includeIf (p : Prop) [Decidable p] (x : OrderShape) (xs : List OrderShape) :=
  if p then x :: xs else xs

private theorem includeIf_mem (p : Prop) [Decidable p] (x y : OrderShape) (xs : List OrderShape) :
    y ∈ includeIf p x xs ↔ (p ∧ y = x) ∨ y ∈ xs := by
  by_cases h : p <;> simp [includeIf,h]

private theorem includeIf_unique (p : Prop) [Decidable p] (x : OrderShape) (xs : List OrderShape) :
    (includeIf p x xs).Nodup ↔ (p → x ∉ xs) ∧ xs.Nodup := by
  by_cases h : p <;> simp [includeIf,h]

/-- Names of exactly the orders at length l, without expanding any Hilbert function. -/
def orders (l : ℕ) : List OrderShape :=
  includeIf (6 ≤ l) (.ladder 1) <|
  includeIf (8 ≤ l ∧ l%2 = 0) (.ladder ((l-4)/2)) <|
  includeIf (l = 10) .sevenShort <|
  includeIf (12 ≤ l) .sevenLong <|
  includeIf (l = 12) .eightB <|
  includeIf (l = 15) .eightC <|
  includeIf (l = 6 ∨ l = 8) .pencil <|
  includeIf (7 ≤ l) .nineTail <|
  includeIf (8 ≤ l ∧ (l%6 = 2 ∨ l%6 = 4)) (.layers ((l-8)/2)) <|
  includeIf (12 ≤ l) .twelve (regular l)

theorem orders_nodup (l : ℕ) : (orders l).Nodup := by
  have h := regular_nodup l
  simp only [orders,includeIf_unique,includeIf_mem,h,and_true]
  simp [regular]
  omega

private theorem regular_mem (l : ℕ) (d : OrderShape) :
    d ∈ regular l ↔
      (∃ n, 1 ≤ n ∧ n ≤ (l-3) + min l 1 ∧ d = .chain n) ∨
      (∃ t, 2 ≤ t ∧ 4*t+3 ≤ l ∧ d = .triangle t) := by
  simp only [regular,List.mem_append,List.mem_map,List.mem_range]
  constructor
  · rintro (⟨i,h,rfl⟩ | ⟨i,h,rfl⟩)
    · exact .inl ⟨i+1,by omega,by omega,rfl⟩
    · exact .inr ⟨i+2,by omega,by omega,rfl⟩
  rintro (⟨n,hn,h,rfl⟩ | ⟨t,ht,h,rfl⟩)
  · exact .inl ⟨n-1,by omega,by congr 1; omega⟩
  · exact .inr ⟨t-2,by omega,by congr 1; omega⟩

theorem mem_orders (l : ℕ) (d : OrderShape) : d ∈ orders l ↔ Occurs l d := by
  rw [occurs_iff]
  cases d <;> simp [orders,includeIf_mem,regular_mem,allowed] <;> omega

private theorem includeIf_length (p : Prop) [Decidable p] (x : OrderShape) (xs : List OrderShape) :
    (includeIf p x xs).length = (if p then 1 else 0) + xs.length := by
  by_cases h : p <;> simp [includeIf,h, Nat.add_comm]

/-- An arithmetic count. It uses only a constant number of operations on l. -/
def count (l : ℕ) : ℕ :=
  (l-3) + min l 1 + (l-7)/4 + (if 6 ≤ l then 1 else 0) +
  (if 8 ≤ l ∧ l%2 = 0 then 1 else 0) + (if l = 10 then 1 else 0) +
  (if 12 ≤ l then 2 else 0) + (if l = 12 then 1 else 0) +
  (if l = 15 then 1 else 0) + (if l = 6 ∨ l = 8 then 1 else 0) +
  (if 7 ≤ l then 1 else 0) + (if 8 ≤ l ∧ (l%6 = 2 ∨ l%6 = 4) then 1 else 0)

theorem length_orders (l : ℕ) : (orders l).length = count l := by
  have h : (if 12 ≤ l then 2 else 0) =
      (if 12 ≤ l then 1 else 0) + (if 12 ≤ l then 1 else 0) := by split <;> rfl
  simp only [orders,includeIf_length,regular,List.length_append,List.length_map,
    List.length_range,count,h]
  ac_rfl

theorem count_formula (l : ℕ) (h : 16 ≤ l) :
    count l = l+2 + (l-7)/4 + (if l%2 = 0 then 1 else 0) +
      (if l%6 = 2 ∨ l%6 = 4 then 1 else 0) := by
  simp only [count,show 6 ≤ l by omega,show 7 ≤ l by omega,show 8 ≤ l by omega,
    show 12 ≤ l by omega,show l ≠ 6 by omega,show l ≠ 8 by omega,show l ≠ 10 by omega,
    show l ≠ 12 by omega,show l ≠ 15 by omega,if_true,if_false,true_and,false_or]
  omega

theorem count_shift (l : ℕ) (h : 16 ≤ l) : count (l+12) = count l + 15 := by
  rw [count_formula l h, count_formula _ (by omega), show (l+12)%2 = l%2 by omega,
    show (l+12)%6 = l%6 by omega]
  omega

theorem shift_sharp : count 15 = 20 ∧ count 27 = 34 := by decide

end FiniteHilbert.OrderShape
