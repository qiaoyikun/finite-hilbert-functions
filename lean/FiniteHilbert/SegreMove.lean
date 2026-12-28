import FiniteHilbert.SegreWeights
import Mathlib.Tactic.LinearCombination

/-! A single fractional change of variables on a whole block list. -/
noncomputable section
open FiniteHilbert.RegularPencil Module LinearMap FiniteHilbert.Operator
namespace FiniteHilbert.Segre

open scoped Classical

variable {K : Type*} [Field K] {U : Type*} [AddCommGroup U] [Module K U]
variable {T : End K U} {L : Blocks K} {s t : K}
variable {M : Blocks K} {a b c d : K}

def move (a b c d x : K) := (c+d*x)/(a+b*x)
def moved (L : Blocks K) (a b c d : K) : Blocks K := L.map fun x ↦ (move a b c d x.1,x.2)

def Match (L M : Blocks K) :=
  ∃ a b c d : K, a*d-b*c ≠ 0 ∧ Avoids L a b ∧ (moved L a b c d).Perm M

theorem moved_valid (h : valid L) : valid (moved L a b c d) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact h x hx

theorem moved_size (L : Blocks K) (a b c d : K) :
    size (moved L a b c d) = size L := by simp [size,moved,Function.comp_def]

theorem Match.size_eq (h : Match L M) : size L = size M := by
  obtain ⟨a,b,c,d,_,_,p⟩ := h
  exact (moved_size L a b c d).symm.trans ((p.map _).sum_eq)

theorem Match.refl (L : Blocks K) : Match L L := by
  refine ⟨1,0,0,1,by simp,by simp [Avoids],?_⟩
  simp [moved,move]

theorem nonpole (hd : a*d-b*c ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by
  by_contra! h
  simp [h] at hd

theorem finite_row (hd : a*d-b*c ≠ 0) (t : K) : c-t*a ≠ 0 ∨ d-t*b ≠ 0 := by
  by_contra! h
  apply hd
  linear_combination a*h.2 - b*h.1

theorem moved_profile (h : Avoids L a b) (t c d : K) (j : ℕ) :
    profile (moved L a b c d) t j = weight L (c-t*a) (d-t*b) j := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨x,n⟩ := x
    have hx : a+b*x ≠ 0 := h (x,n) List.mem_cons_self
    have hy : Avoids L a b := fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have he : move a b c d x = t ↔ c-t*a+(d-t*b)*x = 0 := by
      rw [move,div_eq_iff hx]
      constructor
      · intro hz
        linear_combination hz
      intro hz
      linear_combination hz
    change profile ((move a b c d x,n)::moved L a b c d) t j = _
    rw [profile_cons,weight_cons,he,ih hy]

end FiniteHilbert.Segre
