import FiniteHilbert.Cardinality
import FiniteHilbert.Chains
import FiniteHilbert.MiddleBinary
import FiniteHilbert.LongBinary
import FiniteHilbert.CubicDiagram
import FiniteHilbert.QuarticDiagram
import FiniteHilbert.SevenDiagram
import FiniteHilbert.EightDiagram
import FiniteHilbert.PencilOutputs
import FiniteHilbert.NineDiagram
import FiniteHilbert.TenDiagram
import FiniteHilbert.PencilDiagram
import FiniteHilbert.DefectDiagram
import FiniteHilbert.TernaryDiagram

/-!
# Classification and degeneration order

This file assembles the individual orbit classifications. The order on
unmarked classes is the order from Zariski closure of radical laws.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert

variable {H : HF}

namespace Row

/-- Use the individual normal-form maps. This specifies the labels even
when two vertices can be exchanged by an automorphism of the diagram. -/
def iso (r : Row H) : r.diagram.V ≃o Classes H := by
  cases r with
  | field => exact fieldDiagram
  | f1 _ _ hn he => exact fullDiagram hn he
  | f2 n _ hn hs => exact Stretch.diagram (n := n) (by omega) hs
  | f3 n hn => exact OneQuadric.diagram (n := n) (by omega)
  | f4zero t ht =>
    have he : Binary.Short.H (t+1) = [1,2] ++ block 2 t := by
      simp [Binary.Short.H,TwoStrings.hilbert,block,List.replicate_succ]
    have hi := Binary.Short.diagram (a := t+1) (by omega)
    rw [he] at hi
    exact hi
  | f4one t ht =>
    have he : Binary.Middle.H (t+1) = [1,2] ++ block 2 t ++ [1] := by
      simp [Binary.Middle.H,TwoStrings.hilbert,block,List.replicate_succ]
    have hi := Binary.Middle.diagram ht
    rw [he] at hi
    exact hi
  | f4long t s ht hs =>
    have he : TwoStrings.hilbert (t+1) s = [1,2] ++ block 2 t ++ block 1 s := by
      simp [TwoStrings.hilbert,block,List.replicate_succ]
    have hi := Binary.Long.diagram ht hs
    rw [he] at hi
    exact hi
  | f5 s hs =>
    match s with
    | 0 => omega
    | t+1 => exact ScalarTail.Three.diagram t
  | f6 s hs =>
    match s with
    | 0 | 1 => omega
    | t+2 => exact ScalarTail.Four.diagram t
  | f7short => exact Seven.shortDiagram
  | f7long s hs =>
    match s with
    | 0 | 1 => omega
    | t+2 => exact Seven.longDiagram t (by omega)
  | f8a => exact Eight.three.diagram
  | f8b => exact Eight.four.diagram
  | f8c => exact Eight.five.diagram
  | f9zero => exact Pencils.outputDiagram
  | f9tail s hs =>
    match s with
    | 0 => omega
    | t+1 => exact Nine.diagram t
  | f10 m hm => exact Ten.diagram m hm
  | f11a => exact Pencils.relationDiagram
  | f11b => exact Eleven.diagram Eleven.basis.some
  | f12 s hs =>
    match s with
    | 0 | 1 => omega
    | t+2 => exact Twelve.diagram t

/-- Theorem 1.1 for the complete list, including all unbounded rows. -/
theorem realized (r : Row H) : r.Realized := ⟨r.iso⟩

theorem path_iff (r : Row H) (a b : r.diagram.V) :
    Degenerates (rep (r.iso a)).val (rep (r.iso b)).val ↔ Relation.ReflTransGen Arrow a b :=
  (le_iff _ _).symm.trans (r.iso.le_iff_le.trans (reach_iff a b).symm)

theorem arrow_iff (r : Row H) (a b : r.diagram.V) :
    Arrow (r.iso a) (r.iso b) ↔ Arrow a b := apply_covBy_apply_iff r.iso

theorem counts (r : Row H) : Statistics (Classes H) r.numbers r.peaks :=
  r.realized.counts

theorem finite (r : Row H) : Finite (Classes H) := Finite.of_equiv _ r.iso.toEquiv

theorem closed (r : Row H) : Nat.card {a : Classes H // ClosedOrbit a} = 1 :=
  r.realized.closed

theorem components (r : Row H) : Nat.card (Components H) = r.peaks :=
  r.realized.components

theorem irreducible (r : Row H) : (equations (X H)).IsPrime ↔ r.peaks = 1 :=
  r.realized.irreducible

theorem bottom (r : Row H) : ∃! a : Classes H, IsBot a := by
  haveI := r.finite
  obtain ⟨hs,⟨a⟩⟩ := Nat.card_eq_one_iff_unique.mp r.counts.minima
  have hb : IsBot a.val := by
    intro b
    obtain ⟨c,hcb,hc⟩ := Finite.exists_le_minimal (p := fun _ ↦ True) (a := b) trivial
    have hm : IsMin c := fun _ h ↦ hc.2 trivial h
    exact (hs.elim (⟨c,hm⟩ : {x : Classes H // IsMin x}) a) ▸
      (show (⟨c,hm⟩ : {x : Classes H // IsMin x}).val ≤ b from hcb)
  exact ⟨a.val,hb,fun b h ↦ le_antisymm (h _) (hb _)⟩

end Row

/-- The list, the exact orbit orders, and the continuum alternative.
Admissibility is required only in the third clause. -/
theorem classification_theorem (H : HF) :
    (Nonempty (Classes H) ∧ Finite (Classes H) ↔ Nonempty (Row H)) ∧
    (∀ r : Row H, Nonempty (r.diagram.V ≃o Classes H) ∧
      Statistics (Classes H) r.numbers r.peaks) ∧
    (Admissible H → (Nonempty (Classes H ≃ ℂ) ↔ ¬ Nonempty (Row H))) := by
  refine ⟨(finite_list H).trans Row.complete.symm,fun r ↦ ⟨r.realized,r.counts⟩,?_⟩
  intro h
  rw [Row.complete]
  exact (classification h).2

def Exceptional (H : HF) : Prop := ∃ s, 1 ≤ s ∧ H = [1,3,2] ++ block 1 s

theorem Row.two_iff (r : Row H) : r.peaks = 2 ↔ Exceptional H := by
  constructor
  · cases r <;> simp [peaks]
    case f9tail s hs => exact ⟨s,hs,rfl⟩
  rintro ⟨s,hs,rfl⟩
  exact r.components.symm.trans (Row.f9tail s hs).components

theorem Row.one_iff (r : Row H) : r.peaks = 1 ↔ ¬Exceptional H := by
  rw [← r.two_iff]
  cases r <;> simp [peaks]

/-- Corollary 1.2 in the fixed-function locus of laws. -/
theorem law_corollary (r : Row H) :
    (∃! a : Classes H, IsBot a) ∧
    Nat.card {a : Classes H // ClosedOrbit a} = 1 ∧
    ((equations (X H)).IsPrime ↔ ¬Exceptional H) ∧
    (Nat.card (Components H) = 2 ↔ Exceptional H) ∧
    (Nat.card (Components H) = 1 ↔ ¬Exceptional H) := by
  rw [r.components]
  exact ⟨r.bottom,r.closed,r.irreducible.trans r.one_iff,r.two_iff,r.one_iff⟩

end FiniteHilbert
