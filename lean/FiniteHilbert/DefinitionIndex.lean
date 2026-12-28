import FiniteHilbert.DegreeTower

/-! The index is attained when a degree divides every other degree
and is itself the degree of a field of definition. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Descent
open Parameters
open scoped Classical

variable {H : HF} {a : Classes H} {k : Subfield ℂ} {n : ℕ}

structure AttainedIndex (k : Subfield ℂ) (a : Classes H) (n : ℕ) : Prop where
  attained : n ∈ formDegrees k a
  divides : ∀ m ∈ formDegrees k a, n ∣ m

theorem AttainedIndex.least (hi : AttainedIndex k a n) : IsLeast (formDegrees k a) n :=
  ⟨hi.attained,fun m hm ↦ Nat.le_of_dvd (formDegrees_pos hm) (hi.divides m hm)⟩

theorem AttainedIndex.gcd (hi : AttainedIndex k a n) (r : ℕ) :
    r ∣ n ↔ ∀ m ∈ formDegrees k a, r ∣ m :=
  ⟨fun h m hm ↦ h.trans (hi.divides m hm),fun h ↦ h n hi.attained⟩

theorem AttainedIndex.unique {m : ℕ} (hi : AttainedIndex k a n) (hj : AttainedIndex k a m) :
    n = m := hi.least.unique hj.least

theorem AttainedIndex.scale (hf : (classOrbit k a).Finite)
    (hi : AttainedIndex (moduliField k a) a n) :
    AttainedIndex k a ((classOrbit k a).ncard * n) := by
  constructor
  · rw [scale_degrees hf]
    exact Set.mem_image_of_mem _ hi.attained
  intro m hm
  rw [scale_degrees hf] at hm
  obtain ⟨z,hz,rfl⟩ := hm
  exact Nat.mul_dvd_mul_left _ (hi.divides z hz)

theorem HasForm.index (h : HasForm k a) : AttainedIndex k a 1 :=
  ⟨one_mem_formDegrees.mpr h,fun _ _ ↦ one_dvd _⟩

end FiniteHilbert.Descent
