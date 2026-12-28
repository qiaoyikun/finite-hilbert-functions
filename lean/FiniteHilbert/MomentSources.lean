import FiniteHilbert.MomentLocal
import FiniteHilbert.MarkedSources

/-! Dimension of the complete family of immediate sources in either diagram. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] [DecidableEq K] {d n k j : ℕ}
variable {φ : K →+* ℂ} {u v : Fin d → ℂ} {S T : System d K}
variable {H : HilbertModality.HF}
open scoped Classical

open HilbertModality Presentation Moduli
open scoped ENat

open Parameters
variable {D : BinaryForms.Diagram H d}

def Incidence.sourceDimension (s : Incidence d) : Option ℕ :=
  match s.incoming with
  | some 0 => none
  | some (_+1) => some 0
  | none => some (d-s.pair-2)

theorem Incidence.infinite {s : Incidence d} (h : s.incoming = none) :
    s.count = 2 ∧ d-s.pair ≠ 1 ∧ d-s.pair ≠ 2 := by
  unfold Incidence.incoming at h
  split_ifs at h
  simp_all

theorem finite_dimension {A : Set (Classes H)} (h : A.encard = (n : ℕ∞)) :
    affineDim (code '' A) = (if n = 0 then ⊥ else natDim 0) := by
  split
  · rename_i hz
    rw [hz,Nat.cast_zero,Set.encard_eq_zero] at h
    rw [h,Set.image_empty,affineDim_empty]
  rename_i hn
  have hf : A.Finite := Set.encard_ne_top_iff.mp (by simp [h])
  have hp : A.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    rw [ne_eq,← Set.encard_eq_zero,h]
    exact_mod_cast hn)
  obtain ⟨a,ha⟩ := hp
  apply le_antisymm (affineDim_le_zero_of_finite (hf.image _))
  rw [← affineDim_singleton (code a)]
  exact affineDim_mono (Set.singleton_subset_iff.mpr ⟨_,ha,rfl⟩)

theorem source_dimension (hD : Marked.Equivariant D) (hd : 0 < d) (u : Fin d → ℂ) :
    affineDim (code '' {a | Arrow a (D.map u)}) =
      (incidence u).sourceDimension.elim ⊥ natDim := by
  rw [Incidence.sourceDimension]
  cases hi : (incidence u).incoming with
  | some n =>
    have he := congrArg Prod.fst (describes D hd u).counts
    rw [hi] at he
    have hh : {a | Arrow a (D.map u)}.encard = (n : ℕ∞) := he
    rw [finite_dimension hh]
    cases n <;> simp
  | none =>
    obtain ⟨h₂,h₁,_⟩ := Incidence.infinite hi
    have hp : (points u).card = 2 := h₂
    have hv : Valid d (incidence u).pair := (pairCode_spec (RingHom.id ℂ) hp).1
    have he : D.map u = D.twoPoint (incidence u).pair := D.pair_vertex (RingHom.id ℂ) hp
    rw [he]
    exact Marked.source_dimension hD hv (by unfold Valid at hv; omega)


theorem Represents.sourceDimension (h : Represents φ S u)
    (hD : Marked.Equivariant D) (hd : 0 < d) :
    affineDim (code '' {a | Arrow a (D.map (-u))}) = S.incidence.sourceDimension.elim ⊥ natDim := by
  rw [h.incidence,source_dimension hD hd]

end FiniteHilbert.Moments
