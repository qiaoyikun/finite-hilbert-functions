import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Exact row rank over the rationals, certified over the complex numbers

Use the first nonzero coordinate of each surviving row. The list of
rows may contain zero rows and dependencies in any order.
-/
open Module

namespace FiniteHilbert.ExactRank

variable {n : ℕ} {x y : Fin n → ℚ} {i : Fin n}

def pivot (x : Fin n → ℚ) : Option (Fin n) :=
  (List.finRange n).find? (fun i ↦ decide (x i ≠ 0))

theorem pivot_ne (h : pivot x = some i) : x i ≠ 0 := by
  unfold pivot at h
  simpa using List.find?_some h

theorem pivot_none : pivot x = none ↔ x = 0 := by
  simp [pivot,List.find?_eq_none,funext_iff]

/-- Materialize each row before looking for the next pivot. Splitting the
two maps prevents repeated evaluation of earlier elimination steps. -/
@[noinline] def materialize (xs : List (Fin n → ℚ)) : List (Vector ℚ n) :=
  xs.map Vector.ofFn

def cache (xs : List (Fin n → ℚ)) : List (Fin n → ℚ) :=
  (materialize xs).map fun a i ↦ a[i]

theorem cache_eq (xs : List (Fin n → ℚ)) : cache xs = xs := by
  have h : (fun x : Fin n → ℚ ↦ fun i : Fin n ↦ (Vector.ofFn x)[i]) = id := by
    funext x i
    simp
  rw [cache,materialize,List.map_map]
  exact (congrArg (fun f ↦ xs.map f) h).trans (List.map_id _)

def clearAt (x : Fin n → ℚ) (i : Fin n) (y : Fin n → ℚ) : Fin n → ℚ :=
  let a := y i / x i
  fun j ↦ y j - a * x j

def rows (l : List (Fin n → ℚ)) : ℕ :=
  match l with
  | [] => 0
  | x :: xs =>
    match pivot x with
    | none => rows xs
    | some i => rows (cache (xs.map (clearAt x i))) + 1
termination_by l.length
decreasing_by all_goals simp [cache_eq]

noncomputable def extend (x : Fin n → ℚ) : Fin n → ℂ := fun i ↦ x i

noncomputable def space (l : List (Fin n → ℚ)) :=
  Submodule.span ℂ (extend '' {x | x ∈ l})

theorem cons (x : Fin n → ℚ) (xs : List (Fin n → ℚ)) :
    space (x::xs) = Submodule.span ℂ {extend x} ⊔ space xs := by
  rw [space,show {y | y ∈ x :: xs} = insert x {y | y ∈ xs} by ext; simp,
    Set.image_insert_eq,Submodule.span_insert]
  rfl

theorem row_mem {l : List (Fin n → ℚ)} (h : x ∈ l) : extend x ∈ space l :=
  Submodule.subset_span ⟨_,h,rfl⟩

theorem clear_eq (x y : Fin n → ℚ) (i : Fin n) :
    extend (clearAt x i y) = extend y - ((y i : ℂ)/(x i : ℂ)) • extend x := by
  ext j
  simp [extend,clearAt]

theorem span_clear (x : Fin n → ℚ) (xs : List (Fin n → ℚ)) (i : Fin n) :
    space (x :: xs.map (clearAt x i)) = space (x :: xs) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    obtain rfl|hm := List.mem_cons.mp hy
    · exact row_mem (List.mem_cons_self ..)
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
    rw [clear_eq]
    exact Submodule.sub_mem _ (row_mem (List.mem_cons_of_mem _ hz))
      (Submodule.smul_mem _ _ (row_mem (List.mem_cons_self ..)))
  apply Submodule.span_le.mpr
  rintro _ ⟨y,hy,rfl⟩
  obtain rfl|hm := List.mem_cons.mp hy
  · exact row_mem (List.mem_cons_self ..)
  have hh : extend (clearAt x i y) ∈ space (x :: xs.map (clearAt x i)) :=
    row_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem hm))
  rw [clear_eq] at hh
  simpa using Submodule.add_mem _ hh (Submodule.smul_mem _ ((y i : ℂ)/(x i : ℂ))
    (row_mem (List.mem_cons_self ..)))

theorem misses (h : x i ≠ 0) (xs : List (Fin n → ℚ)) :
    extend x ∉ space (xs.map (clearAt x i)) := by
  have he : space (xs.map (clearAt x i)) ≤
      LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
    change (↑(u i - u i / x i * x i) : ℂ) = 0
    rw [div_mul_cancel₀ _ h,sub_self,Rat.cast_zero]
  intro hx
  have hz : (↑(x i) : ℂ) = 0 := he hx
  exact h (by exact_mod_cast hz)

theorem step (h : x i ≠ 0) (xs : List (Fin n → ℚ)) :
    finrank ℂ (space (x::xs)) = finrank ℂ (space (xs.map (clearAt x i))) + 1 := by
  have hx : extend x ≠ 0 := by
    intro he
    exact misses h xs (by rw [he]; exact Submodule.zero_mem _)
  let U := space (xs.map (clearAt x i))
  have hd := (Submodule.disjoint_span_singleton' (K := ℂ) hx).mpr (misses h xs)
  rw [← span_clear x xs i,cons,sup_comm]
  have he := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span ℂ {extend x})
  rw [hd.eq_bot,finrank_bot,add_zero,finrank_span_singleton hx] at he
  exact he

theorem correct (xs : List (Fin n → ℚ)) : rows xs = finrank ℂ (space xs) := by
  cases xs with
  | nil =>
    have h : {x | x ∈ ([] : List (Fin n → ℚ))} = ∅ := by ext; simp
    rw [space,h,Set.image_empty,Submodule.span_empty,finrank_bot,rows]
  | cons x xs =>
    rw [rows]
    cases h : pivot x with
    | none =>
      have he := pivot_none.mp h
      subst x
      rw [cons,show extend (0 : Fin n → ℚ) = 0 by ext; simp [extend],
        Submodule.span_singleton_eq_bot.mpr rfl,bot_sup_eq]
      exact correct _
    | some i =>
      simp only [cache_eq]
      rw [step (pivot_ne h)]
      exact congrArg (· + 1) (correct _)
termination_by xs.length
decreasing_by all_goals simp

theorem space_of_rows {α : Type} (l : List α) (hl : ∀ i, i ∈ l)
    (x : α → Fin n → ℚ) (y : α → Fin n → ℂ)
    (he : ∀ i, extend (x i) = y i) :
    space (l.map x) = Submodule.span ℂ (Set.range y) := by
  unfold space
  congr 1
  ext v
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact ⟨i,(he i).symm⟩
  rintro ⟨i,rfl⟩
  exact ⟨x i,List.mem_map_of_mem (hl i),he i⟩

end FiniteHilbert.ExactRank
