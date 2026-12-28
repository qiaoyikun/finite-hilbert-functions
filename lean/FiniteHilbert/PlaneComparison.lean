import FiniteHilbert.PlaneAnswers

/-! The specialization order on two rational inputs. -/
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic.Input

namespace Label

def parameter : Label → Option (Option ℚ)
  | regular t => some t
  | triangle | secant => some (some (-27/4))
  | _ => none

/-- The arrow of specialization runs from the first argument to the second. -/
def specializes (l m : Label) : Bool :=
  decide (m = l ∨ m.presentation < l.presentation ∧
    (m.parameter = none ∨ m.parameter = l.parameter))

def covers (l m : Label) : Bool := decide (m ∈ l.targets)

theorem cast_injective : Function.Injective castKey := by
  intro x y
  cases x <;> cases y <;> simp [castKey]
  rename_i a b
  cases a <;> cases b <;> simp

theorem read_parameter (l : Label) : castKey l.parameter = l.vertex.key := by
  cases l <;> norm_num [castKey,parameter,vertex,Vertex.key,nodal]

theorem read_rank (m l : Label) :
    level m.vertex < level l.vertex ↔ m.presentation < l.presentation := by
  cases m <;> cases l <;> simp [level,vertex,presentation]

variable {H : HF} (P : Panel H) (l m : Label)

theorem specializes_correct :
    l.specializes m = true ↔ P.labels m.vertex ≤ P.labels l.vertex := by
  rw [specializes,decide_eq_true_eq,P.labels.le_iff_le,below_iff,injective.eq_iff,read_rank,
    ← read_parameter,← read_parameter,show (none : Option (Option ℂ)) = castKey none from rfl,
    cast_injective.eq_iff,cast_injective.eq_iff]

theorem covers_correct :
    l.covers m = true ↔ Arrow (P.labels l.vertex) (P.labels m.vertex) := by
  rw [covers,decide_eq_true_eq,P.covers,← target_iff]
  simp [injective.eq_iff]

end Label

open Moduli Calculator
open scoped ENat

variable {c d : Data ℚ} {l m : Label}

/-- A report describes a class, including its full set of complex neighbours. -/
structure Reports {H : HF} (P : Panel H) (a : Classes H) (l : Label) : Prop where
  point : a = P.labels l.vertex
  dimensions : dimensionsOf a = l.dims H
  numbers : valencies a = (Label.size l.incoming,(l.targets.length : ℕ∞))
  outgoing : ∀ b, Arrow a b ↔ ∃ m ∈ l.targets, b = P.labels m.vertex
  incoming : ∀ b, Arrow b a ↔ l.sources.elim (∃ t, b = P.labels (.regular t))
      (fun s ↦ ∃ m ∈ s, b = P.labels m.vertex)
  typical : a ∈ CofiniteDiagram.typical (Classes H) ↔ l.smooth = true

theorem reports {H : HF} (P : Panel H) (l : Label) : Reports P (P.labels l.vertex) l :=
  ⟨rfl,(l.dims_correct P).symm,l.counts_correct P,l.targets_correct P,l.sources_correct P,
    (P.typical_iff l.vertex).trans l.smooth_iff.symm⟩

theorem answer (h : classify c = some l) :
    classify l.model = some l ∧ ∃ hz : equation c ≠ 0,
      Reports relationsPanel (relShape.point hz) l ∧
      Reports outputsPanel (polarPair.dual (relShape.point hz)) l := by
  obtain ⟨hz,he⟩ := (classify_iff l).mp h
  refine ⟨l.readback,hz,?_⟩
  rw [he]
  exact ⟨reports relationsPanel l,reports outputsPanel l⟩

theorem Reports.compare {H : HF} {P : Panel H} {a b : Classes H}
    (x : Reports P a l) (y : Reports P b m) :
    (a = b ↔ l = m) ∧ (b ≤ a ↔ l.specializes m = true) ∧
      (Arrow a b ↔ l.covers m = true) := by
  rw [x.point,y.point,P.labels.injective.eq_iff,Label.injective.eq_iff,
    l.specializes_correct P,l.covers_correct P]
  simp

theorem same_class (hc : equation c ≠ 0) (hd : equation d ≠ 0) :
    (relShape.point hc = relShape.point hd ↔ classify c = classify d) ∧
    (polarPair.dual (relShape.point hc) = polarPair.dual (relShape.point hd) ↔
      classify c = classify d) := by
  obtain ⟨l,hl⟩ := Option.ne_none_iff_exists'.mp (mt classify_none.mp (equation_ne.mp hc))
  obtain ⟨m,hm⟩ := Option.ne_none_iff_exists'.mp (mt classify_none.mp (equation_ne.mp hd))
  obtain ⟨_,_,x,y⟩ := answer hl
  obtain ⟨_,_,x',y'⟩ := answer hm
  rw [hl,hm,Option.some.injEq]
  exact ⟨(x.compare x').1,(y.compare y').1⟩

end FiniteHilbert.TernaryCubic.Input
