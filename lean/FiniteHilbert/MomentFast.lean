import FiniteHilbert.MomentIncidence
import FiniteHilbert.MomentTest

/-! First compare point counts and labels. Only the remaining cases need the grid. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] [DecidableEq K] {d n k j : ℕ}
variable {φ : K →+* ℂ} {u v : Fin d → ℂ} {S T : System d K}
variable {H : HilbertModality.HF}
open scoped Classical

theorem below_of_small (D : BinaryForms.Diagram H d) (hd : 0 < d)
    (h : incidence u = incidence v) (hs : (incidence v).count ≤ 2) :
    D.map v ≤ D.map u := by
  rw [D.order]
  right
  have hp := distinct_pos hd v
  change distinct v ≤ 2 at hs
  by_cases h1 : distinct v = 1
  · exact Or.inl h1
  refine Or.inr ⟨by omega,?_⟩
  have he : sizes u = sizes v := congrArg Incidence.labels h
  let i : Fin d := ⟨0,hd⟩
  have hmem : minor v i ∈ sizes v := mem_sizes.mpr ⟨i,rfl⟩
  exact ⟨_,he.symm ▸ hmem,hmem⟩

theorem small_iff (D : BinaryForms.Diagram H d) (hd : 0 < d)
    (hs : (incidence v).count ≤ 2) :
    D.map u = D.map v ↔ incidence u = incidence v := by
  refine ⟨incidence_eq D,fun h ↦ ?_⟩
  exact le_antisymm (below_of_small D hd h.symm (h.symm ▸ hs)) (below_of_small D hd h hs)

def System.compareAt (S T : System d K) (s t : Incidence d) : Bool :=
  if s = t then
    if t.count ≤ 2 then true else S.through T (t.count * (d-1))
  else false

theorem Represents.compareAt (h : Represents φ S u) (g : Represents φ T v)
    (D : BinaryForms.Diagram H d) (hd : 0 < d) :
    S.compareAt T (Moments.incidence (-u)) (Moments.incidence (-v)) = true ↔ D.map (-u) = D.map (-v) := by
  unfold System.compareAt
  split
  · rename_i he
    split
    · rename_i hs
      exact iff_of_true rfl ((small_iff D hd hs).mpr he)
    · exact h.through g D hd (Nat.mul_le_mul_right _ (signals_card _))
  · rename_i he
    exact iff_of_false (by decide) (fun e ↦ he (incidence_eq D e))

end FiniteHilbert.Moments
