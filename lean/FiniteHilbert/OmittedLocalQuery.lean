import FiniteHilbert.FixedDeterminantFiber
import FiniteHilbert.LocalQueryWitness

/-! Realize the two lists with the same specified determinant and all remaining entries equal. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
open FiniteHilbert.RegularPencil FiniteHilbert.Congruence FiniteHilbert.SingularPencil
namespace FiniteHilbert.Segre.LocalTest

variable {n k b : ℕ} {A B D : Projection n 2} {x y : Classes [1,n,2]}
variable {P Q : Blocks ℂ} {t z : ℂ} {L M : List ℕ} {mode : ℂ → Bool}
variable {S : Finset ℂ} {X : Σ _ : ℂ, ℕ}

def value (U : Fiber D) (mode : ℂ → Bool) (X : Σ _ : ℂ, ℕ) :=
  entryAt U.regular mode X.1 X.2

theorem omit_query (hn : 3 ≤ n) (g : Regular (tensor D) first) (hd : Function.Surjective D)
    (mode : ℂ → Bool) (hx : X ∈ queries D S) :
    ∃ U V : Fiber D, U.algebraClass ≠ V.algebraClass ∧
      ∀ Y ∈ queries D S, Y ≠ X → value U mode Y = value V mode Y := by
  obtain ⟨t,b⟩ := X
  obtain ⟨P,hp⟩ := record (op g)
  have ha := hp.nonscalar.mpr ((onto_iff g).mp hd)
  have hh : size P = n := by rw [hp.dim]; simp [Vec]
  obtain ⟨_,hb,hb'⟩ := query_mem.mp hx
  rw [order_total g hp] at hb'
  have hd' : total P t ≤ size P := Nat.le.intro (rest_size P t)
  obtain ⟨L,M,h⟩ := contrast (by omega : 3 ≤ size P) hd' hb hb' (mode t)
  obtain ⟨U,hu⟩ := build g hp ha h.left
  obtain ⟨V,hv⟩ := build g hp ha h.right
  have hU : Represents (replace P t L) U.algebraClass :=
    ⟨_,U.regular,U.realized,hu⟩
  have hV : Represents (replace P t M) V.algebraClass :=
    ⟨_,V.regular,V.realized,hv⟩
  refine ⟨U,V,mt (hU.eq_iff hV).mp (h.separates P t),?_⟩
  rintro ⟨z,i⟩ hi he
  by_cases hz : z = t
  · subst z
    obtain ⟨_,hi,hc⟩ := query_mem.mp hi
    rw [order_total g hp] at hc
    change entryAt _ _ t i = entryAt _ _ t i
    rw [local_entry U.regular hu,local_entry V.regular hv]
    have hc' : Contrast n (total P t) b (mode t) L M := hh ▸ h
    exact hc'.agree (local_pair _ hu) (local_pair _ hv) _ hi hc (fun e ↦ he (by rw [e]))
  exact foreign_entry _ _ hu hv mode hz i

end FiniteHilbert.Segre.LocalTest
