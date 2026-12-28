import FiniteHilbert.QuarticHasse
import FiniteHilbert.UniformSteps

/-!
# A grading of the actual, infinite specialization order
-/

noncomputable section
namespace FiniteHilbert.TerminalQuartic

open Vertex

def index (a : Classes H) : ℕ := level (diagram.symm a)

@[simp] theorem index_diagram (v : Vertex) : index (diagram v) = level v := by
  simp [index]

theorem index_steps : UnitSteps index := by
  intro a b h
  exact ((edge_iff _ _).mp ((cover_iff _ _).mp
    ((apply_covBy_apply_iff diagram.symm).mpr h))).2

theorem index_min {a : Classes H} (ha : IsMin a) : index a = 0 := by
  rw [(closed_iff a).mp ((closedOrbit_iff a).mpr ha),index_diagram]
  rfl

theorem index_max {a : Classes H} (ha : IsMax a) : index a = 2 := by
  obtain ⟨v,rfl⟩ := diagram.surjective a
  obtain ⟨t,rfl⟩ := (maximal_iff v).mp ha
  rw [index_diagram]
  rfl

def grading : GradeMinOrder ℕ (Classes H) :=
  index_steps.grading (level_strict.comp diagram.symm.strictMono) (fun _ ↦ index_min)

theorem length_eq {d : ℕ} (h : HasLength (Classes H) d) : d = 2 :=
  index_steps.length_eq (fun _ ↦ index_min) (fun _ ↦ index_max) h

theorem flag_size (s : Flag (Classes H)) : (s : Set (Classes H)).ncard = 3 := by
  haveI : Nonempty (Classes H) := ⟨diagram triple⟩
  exact index_steps.flag_size (fun _ ↦ index_min) (fun _ ↦ index_max) s

end FiniteHilbert.TerminalQuartic
