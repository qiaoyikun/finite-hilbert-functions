import FiniteHilbert.MomentIncidence

/-! Neighbours, valencies and dimensions from the original coefficients. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] [DecidableEq K] {d n k j : ℕ}
variable {φ : K →+* ℂ} {u v : Fin d → ℂ} {S T : System d K}
variable {H : HilbertModality.HF}
open scoped Classical

open HilbertModality Presentation Moduli
open scoped ENat

def Incidence.lower (s : Incidence d) : Finset ℕ :=
  if s.count ≤ 1 then ∅ else if s.count = 2 then {0} else s.labels

def Incidence.pair (s : Incidence d) : ℕ := ∑ k ∈ s.labels, k

def Incidence.incoming (s : Incidence d) : Option ℕ :=
  if s.count ≤ 1 then some (d/2)
  else if s.count = 2 then
    if d-s.pair = 1 then some 0 else if d-s.pair = 2 then some 1 else none
  else some 0

def Incidence.dimension (s : Incidence d) := min 3 s.count

def Incidence.maximal (s : Incidence d) := decide (s.dimension = min 3 d)

structure Describes (D : BinaryForms.Diagram H d) (s : Incidence d) (a : Classes H) : Prop where
  dimension : fiberDimension a = s.dimension
  law : orbitDimension a = s.dimension + offset H
  maximal : IsMax a ↔ s.maximal = true
  targets : Flags.children a = D.code '' ↑s.lower
  unique : Set.InjOn D.code ↑s.lower
  counts : valencies a = (asENat s.incoming,↑s.lower.card)
  continuum : s.incoming = none ↔ Nonempty (Sources a ≃ ℂ)

theorem describes (D : BinaryForms.Diagram H d) (hd : 0 < d) (u : Fin d → ℂ) :
    Describes D (incidence u) (D.map u) := by
  have ht := D.local_targets (RingHom.id ℂ) hd u
  refine ⟨D.dim u,?_,?_,ht.1,ht.2,D.local_counts (RingHom.id ℂ) hd u,
    D.incoming_none (RingHom.id ℂ) hd u⟩
  · rw [orbit_shift,D.dim]
    rfl
  · rw [D.maximal,Incidence.maximal,decide_eq_true_eq]
    rfl

theorem Represents.local_data (h : Represents φ S u)
    (D : BinaryForms.Diagram H d) (hd : 0 < d) :
    Describes D S.incidence (D.map (-u)) := by
  rw [h.incidence]
  exact describes D hd _

end FiniteHilbert.Moments
