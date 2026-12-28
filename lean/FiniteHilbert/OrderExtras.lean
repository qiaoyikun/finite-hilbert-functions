import FiniteHilbert.OrderBase

/-!
# Additional Hilbert functions for a given finite order

The list is empty except for chains and the five-vertex diamond
with an extra minimum. Everything here is evaluated on integers,
without expanding a long block of equal coefficients.
-/

open HilbertModality HilbertModality.Counts FiniteHilbert.Length.Maxima
namespace FiniteHilbert.Inverse

def quadratic (n : ℕ) := (n+1)*n/2

theorem quadratic_eq (n : ℕ) : quadratic n = (n+1).choose 2 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, quadratic]

def extra (p : Prop) [Decidable p] (f : Pattern) (rest : List Pattern) :=
  if p then f :: rest else rest

def extras (l : ℕ) : OrderShape → List Pattern
  | .chain n =>
    extra (3 ≤ n ∧ l = n + quadratic n) ⟨[1,n,quadratic n - 1],0,0⟩ <|
    extra (l = 2*n+1) ⟨[1,2],n-1,0⟩ <|
    extra (n = 3 ∧ 7 ≤ l) ⟨[1,2,3],0,l-6⟩ <|
    extra (n = 3 ∧ l = 9) ⟨[1,2,3,3],0,0⟩ <|
    extra (n = 7 ∧ l = 16) ⟨[1,3,5,7],0,0⟩ []
  | .ladder t => extra (t = 1 ∧ 12 ≤ l) ⟨[1,2,3,4],0,l-10⟩ []
  | _ => []

def ordinary (l : ℕ) (d : OrderShape) : List Pattern := base l d :: extras l d

theorem mem_extra {p : Prop} [Decidable p] {f g : Pattern} {rest : List Pattern} :
    g ∈ extra p f rest ↔ (p ∧ g = f) ∨ g ∈ rest := by
  by_cases h : p <;> simp [extra,h]

theorem ordinary_fits {l : ℕ} {d : OrderShape} (ha : OrderShape.allowed l d)
    (hd : d ≠ .chain 1) {f : Pattern} (hf : f ∈ ordinary l d) :
    Fits l d f.expand := by
  rcases List.mem_cons.mp hf with rfl | h
  · exact base_fits ha hd
  cases d <;> simp only [extras,mem_extra,List.not_mem_nil,or_false] at h
  case chain n =>
    simp only [OrderShape.allowed] at ha
    simp at hd
    rcases h with ⟨⟨hn,hl⟩,rfl⟩ | ⟨hl,rfl⟩ | ⟨⟨rfl,hl⟩,rfl⟩ |
      ⟨⟨rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl⟩
    · rw [quadratic_eq] at hl ⊢
      have := Nat.choose_pos (show 2 ≤ n+1 by omega)
      exact fits_of (Row.f3 n hn) (by simp [Pattern.expand,block]; omega) rfl
    · simp only [Pattern.expand,block,List.replicate_zero,List.append_nil]
      refine fits_of (Row.f4zero (n-1) (by omega)) (by simp; omega) ?_
      rw [Row.orderShape, Nat.sub_add_cancel (by omega)]
    · exact fits_of (Row.f5 (l-6) (by omega)) (by simp [Pattern.expand]; omega) rfl
    · exact fits_of Row.f8a rfl rfl
    · exact fits_of Row.f11b rfl rfl
  case ladder t =>
    rcases h with ⟨⟨rfl,hl⟩,rfl⟩
    exact fits_of (Row.f6 (l-10) (by omega)) (by simp [Pattern.expand]; omega) rfl

theorem ordinary_complete {H : HF} (r : Row H) (hd : r.orderShape ≠ .chain 1) :
    H ∈ (ordinary H.sum r.orderShape).map Pattern.expand := by
  simp only [ordinary,List.map_cons,List.mem_cons]
  cases r
  case field | f1 => exact (hd rfl).elim
  case f3 n hn =>
    right
    have := Nat.choose_pos (show 2 ≤ n+1 by omega)
    apply List.mem_map.mpr
    refine ⟨⟨[1,n,quadratic n-1],0,0⟩,?_,by rw [quadratic_eq]; rfl⟩
    apply mem_extra.mpr
    exact .inl ⟨⟨hn,by simp [quadratic_eq]; omega⟩,rfl⟩
  case f4zero t ht =>
    right
    apply List.mem_map.mpr
    refine ⟨⟨[1,2],t,0⟩,?_,by simp [Pattern.expand,block]⟩
    simp only [Row.orderShape,extras,mem_extra]
    exact .inr (.inl ⟨by simp; omega,rfl⟩)
  case f4long t s ht hs =>
    left
    simp only [Row.orderShape]
    split
    · subst t
      simp [base,Pattern.expand]
      congr 1
      omega
    · simp only [base,Pattern.expand,List.sum_append,sum_block,List.sum_cons,
        List.sum_nil,show 1+(2+0)+2*t+1*s-2*t-3=s by omega]
  case f5 s hs =>
    right
    refine List.mem_map.mpr ⟨⟨[1,2,3],0,s⟩,?_,rfl⟩
    simp only [Row.orderShape,extras,mem_extra]
    exact .inr (.inr (.inl ⟨⟨trivial,by simp; omega⟩,by simp; omega⟩))
  case f6 s hs =>
    right
    refine List.mem_map.mpr ⟨⟨[1,2,3,4],0,s⟩,?_,rfl⟩
    simp only [Row.orderShape,extras,mem_extra]
    exact .inl ⟨⟨trivial,by simp; omega⟩,by simp; omega⟩
  case f8a | f11b => right; decide
  case f2 n s _ _ =>
    left
    simp only [Row.orderShape,base,Pattern.expand,List.sum_append,sum_block,
      List.sum_cons,List.sum_nil]
    rw [show 1+(n+0)+1*s-n-1=s by omega]
    rfl
  case f4one t ht =>
    left
    simp only [Row.orderShape,base,Pattern.expand,List.sum_append,sum_block,
      List.sum_cons,List.sum_nil]
    rw [show 1+(2+0)+2*t+(1+0)-2*t-3=1 by omega]
    rfl
  all_goals
    left
    first | rfl | (simp [Row.orderShape,base,Pattern.expand,block,List.sum_replicate] <;> omega)

end FiniteHilbert.Inverse
