import FiniteHilbert.FeasibleIndexLength
import FiniteHilbert.PencilRankReport

/-! Evaluate the rank and residual size with an optional active dimension. -/
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}
variable {x y : Classes [1,n,2]} {Z : Projection n 2}
open Parameters
variable {u : Classes [1,r,2]} (K : Subfield ℂ)
variable {v : Classes [1,r,2]}
variable {S T : Set (Classes [1,r,2])}
open Determinants
variable {b a z : ℕ}
open BinaryForms.Exact
variable {c d : ℕ}

instance (n b r d : ℕ) : Decidable (Compatible n b r d) := by
  unfold Compatible
  infer_instance

def reportFrom (r : ℕ) (compute : Unit → ℕ) : RankReport :=
  if r ≤ 3 then .finite (compute ()) else .continuum (r-3)

theorem reportFrom_eq (r : ℕ) (compute : Unit → ℕ) :
    reportFrom r compute = rankReport r (compute ()) := rfl

def residualQuery (n b r : ℕ) (a : Option ℕ) : RankReport :=
  let d := (b-r)/2
  if Compatible n b r d then
    let w := regularNumber r + if 0 < d then 1 else 0
    match a with
    | none => reportFrom r (fun _ ↦ lengthCount (n-b) d * w)
    | some m =>
      if FitsLength n b d m then reportFrom r (fun _ ↦ selectedCount n b d m * w)
      else .empty
  else .empty

def residualFamily (n b r : ℕ) : Option ℕ → Set (Classes [1,n,2])
  | none => residualStratum n b r
  | some m => refined n b r m

theorem residualQuery_spec (n b r : ℕ) (a : Option ℕ) :
    RankReport.Spec (residualFamily n b r a) (residualQuery n b r a) := by
  unfold residualQuery
  dsimp only
  split
  · rename_i h
    cases a with
    | none =>
      simp only [residualFamily,reportFrom_eq,lengthCount_spec]
      exact report_correct (residual_constructible n b r) (fun k ↦ h.spectrum k) h.card
    | some m =>
      simp only [residualFamily]
      split
      · rename_i hk
        have he : (refined n b r m).Nonempty := h.fitsLength.mpr hk
        rw [reportFrom_eq,selectedCount_spec h.2.1]
        exact report_correct (Moduli.constructible_locallyClosed (refined_locallyClosed _ _ _ _))
          (fun k ↦ refined_spectrum k he) (fun hr ↦ h.refined_card hr m)
      rename_i hk
      exact Set.not_nonempty_iff_eq_empty.mp (mt h.fitsLength.mp hk)
  rename_i h
  change residualFamily n b r a = ∅
  apply Set.not_nonempty_iff_eq_empty.mp
  intro hu
  have hs : residualFamily n b r a ⊆ residualStratum n b r := by
    cases a
    · exact Set.Subset.rfl
    exact Set.inter_subset_left
  obtain ⟨d,hd⟩ := residual_nonempty.mp (hu.mono hs)
  have he : (b-r)/2 = d := by unfold Compatible at hd; omega
  exact h (he.symm ▸ hd)

end FiniteHilbert.Segre.Kronecker
