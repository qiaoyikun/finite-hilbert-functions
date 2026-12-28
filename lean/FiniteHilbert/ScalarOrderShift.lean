import FiniteHilbert.ScalarPermutations
import FiniteHilbert.DimensionShifts

/-!
# The three dimension labels under an arbitrary isomorphism of long scalar diagrams
-/
noncomputable section
open HilbertModality
namespace FiniteHilbert.LongScalar.Exact
open scoped Classical
open BinaryForms hiding bottom
open BinaryForms.Marked Projection
open Parameters Descent

variable {n e f r i j l : ℕ} {k K : Subfield ℂ} {J : Finset ℕ} {js : List ℕ}
variable (he : n+2 < e) (hf : n+2 < f) {x y : vertices k n e}
variable {p : Equiv.Perm ℕ}
open Presentation
variable {I : Finset ℕ}


theorem radical_eq (n e : ℕ) :
    1 + radicalDim (hilbert (n+2) e) = (Terminal.lower 2 (n+2)).sum + (e+1-(n+2)) := by
  have h : (hilbert (n+2) e).sum = 1 + radicalDim (hilbert (n+2) e) := by
    have hh := head_eq (e := e) (lower n)
    generalize hilbert (n+2) e = H at hh ⊢
    cases H with
    | nil => simp at hh
    | cons a L =>
      simp at hh
      rw [hh]
      rfl
  rw [← h]
  simp [hilbert,HilbertModality.block,List.sum_replicate]

def DimensionShift (x : Space n e) (y : Space n f) :=
  fiberDimension y = fiberDimension x + (f-e) ∧
  derivations y = derivations x + (f-e) ∧
  orbitDimension y = orbitDimension x + (f-e) *
    (radicalDim (hilbert (n+2) e) + radicalDim (hilbert (n+2) f) - 1)

include he hf in
theorem dimensions (hef : e ≤ f) (q : vertices k n e ≃o vertices K n f) (x : vertices k n e) :
    DimensionShift x.val (q x).val := by
  have hp := shifts he hf q x
  have heq := radical_eq n e
  have hfq := radical_eq n f
  have hs : radicalDim (hilbert (n+2) f) = radicalDim (hilbert (n+2) e) + (f-e) := by omega
  refine ⟨by omega,?_,?_⟩
  · have ha : fiberDimension x.val + derivations x.val =
        embDim (hilbert (n+2) e) * radicalDim (hilbert (n+2) e) :=
      (class_dimensions x.val _ (lawOrbit_refl _)).2
    have hb : fiberDimension (q x).val + derivations (q x).val =
        embDim (hilbert (n+2) f) * radicalDim (hilbert (n+2) f) :=
      (class_dimensions (q x).val _ (lawOrbit_refl _)).2
    rw [embDim_eq (lower n)] at ha hb
    omega
  have hh : embDim (hilbert (n+2) e) = embDim (hilbert (n+2) f) := by
    rw [embDim_eq (lower n),embDim_eq (lower n)]
  have hb := emb_le_rad (hilbert (n+2) e)
  rw [embDim_eq (lower n)] at hb
  have hgap := offset_gap hh (by omega)
  rw [embDim_eq (lower n),hs,Nat.add_sub_cancel_left] at hgap
  rw [orbit_shift,orbit_shift,hgap,hs,show radicalDim (hilbert (n+2) e) +
    (radicalDim (hilbert (n+2) e)+(f-e))-1 = radicalDim (hilbert (n+2) e) +
    (radicalDim (hilbert (n+2) e)+(f-e))-2+1 by omega,mul_add,mul_one]
  omega

def fullOrder (he : n+2 < e) : vertices ⊤ n e ≃o Space n e :=
  (OrderIso.setCongr _ _ (Common.top_vertices he)).trans OrderIso.Set.univ

include he hf in
theorem full_dimensions (hef : e ≤ f) (q : Space n e ≃o Space n f) (x : Space n e) :
    DimensionShift x (q x) :=
  dimensions he hf hef (((fullOrder he).trans q).trans (fullOrder hf).symm)
    ((fullOrder he).symm x)

end FiniteHilbert.LongScalar.Exact
