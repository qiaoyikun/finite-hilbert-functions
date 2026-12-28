import FiniteHilbert.MinorWitness
import FiniteHilbert.MinorLines
import FiniteHilbert.MinorCubics

/-! The root type computed from an arbitrary generator on each singular orbit. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

variable {i : Fin 8} {A : Projection 4 2} {F : Forms 2}

theorem cubic_type (hi : i.val < 5) (ha : law A ∈ orbit (fixed (ternaryIndex i)))
    (hf : F ∈ system A 3) (hn : F ≠ 0) :
    qrank (hessian (probe three F)) = typeThree i := by
  have hw : width A 3 = 1 := (congrArg Prod.snd (fixed_width ha)).trans (ternary_three i hi)
  have he := (class_tensor (ternary_rep i) ha).mp rfl
  obtain ⟨s,a,b,c,d,hs,hd,h⟩ := equivalent_lines he hw (topThree_mem i) (three_ne i hi) hf hn
  simp only [three_value i hi,cubicForm] at h
  have ht : typeThree i = 2 ∨ typeThree i = 1 ∨ typeThree i = 0 := by
    unfold typeThree; split_ifs <;> simp
  rcases ht with e|e|e
  · rw [e]
    exact cubic_distinct hs hd (by simpa [e] using h)
  · rw [e]
    exact cubic_double hs hd (by simpa [e] using h)
  · rw [e]
    exact cubic_triple (s := s) (c := c) (d := d) (by simpa [e] using h)

theorem quadratic_type (hi : 6 ≤ i.val) (ha : law A ∈ orbit (fixed (ternaryIndex i)))
    (hf : F ∈ system A 2) (hn : F ≠ 0) :
    qrank (coefficients (probe two F)) = if i = 6 then 2 else 1 := by
  have hw : width A 2 = 1 := (congrArg Prod.fst (fixed_width ha)).trans (ternary_two i hi)
  have he := (class_tensor (ternary_rep i) ha).mp rfl
  obtain ⟨s,a,b,c,d,hs,hd,h⟩ := equivalent_lines he hw (topTwo_mem i) (two_ne i hi) hf hn
  simp only [two_value i hi] at h
  split
  next e => exact quadratic_distinct hs hd (by simpa [e] using h)
  next e => exact quadratic_repeated hs hd (by simpa [e] using h)

end FiniteHilbert.Segre.Four.Probe
