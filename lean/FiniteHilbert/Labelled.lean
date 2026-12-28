import FiniteHilbert.CalculatorCorrect
import FiniteHilbert.Immediate
import FiniteHilbert.UniqueRow

/-!
# The calculator on specified normal forms

A structured key identifies an unmarked class. All statements about
input laws are independent of the coordinates used for the radical.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Calculator

variable {H : HF} (r : Row H)

theorem solve_row : solve H = .finite (result r) := by
  simp [solve,row?_eq r]

theorem solve_eq {D : Result} (h : solve H = .finite D) : D = result r :=
  Answer.finite.inj (h.symm.trans (solve_row r))

def label (a : Classes H) : Key := (listRow r).name (r.iso.symm a)

theorem label_injective : Function.Injective (label r) :=
  (listRow r).unique.comp r.iso.symm.injective

@[simp] theorem label_iso (v : r.diagram.V) :
    label r (r.iso v) = (listRow r).name v := by simp [label]

theorem label_mem (a : Classes H) : label r a ∈ keys (result r).graph :=
  ((listRow r).mem_keys _).mpr ⟨_,rfl⟩

/-- No permutation of a symmetric diagram is left implicit. -/
def labelEquiv : Classes H ≃ {k // k ∈ keys (result r).graph} :=
  Equiv.ofBijective (fun a ↦ ⟨label r a,label_mem r a⟩) (by
    refine ⟨fun _ _ h ↦ label_injective r (congrArg Subtype.val h),?_⟩
    rintro ⟨k,hk⟩
    obtain ⟨v,rfl⟩ := ((listRow r).mem_keys _).mp hk
    exact ⟨r.iso v,Subtype.ext (label_iso r v)⟩)

theorem label_iff (a : Locus H) (v : r.diagram.V) :
    label r (ofLaw a) = (listRow r).name v ↔ a.val ∈ orbit (r.iso v) := by
  rw [← label_iso, (label_injective r).eq_iff,eq_comm]
  exact eq_ofLaw_iff _ _

theorem label_eq_iff (a b : Locus H) :
    label r (ofLaw a) = label r (ofLaw b) ↔ b.val ∈ lawOrbit a.val :=
  (label_injective r).eq_iff.trans (ofLaw_eq_iff a b)

theorem label_edge (a b : Classes H) :
    edge (result r).graph (label r a) (label r b) ↔ Arrow a b :=
  ((listRow r).arrow_iff (r.iso.symm a) (r.iso.symm b)).trans
    (apply_covBy_apply_iff r.iso.symm)

theorem label_path (a b : Classes H) :
    path (result r).graph (label r a) (label r b) ↔ b ≤ a :=
  ((listRow r).path_iff (r.iso.symm a) (r.iso.symm b)).trans r.iso.symm.le_iff_le

/-- On the actual output, arrows detect proper degenerations with
no intermediate orbit, even among all multiplication tensors. -/
theorem labelled_diagram {D : Result} (h : solve H = .finite D) (a b : Locus H) :
    (label r (ofLaw a) ∈ keys D.graph) ∧
    (label r (ofLaw a) = label r (ofLaw b) ↔ b.val ∈ lawOrbit a.val) ∧
    (edge D.graph (label r (ofLaw a)) (label r (ofLaw b)) ↔ Immediate a.val b.val) ∧
    (path D.graph (label r (ofLaw a)) (label r (ofLaw b)) ↔ Degenerates a.val b.val) := by
  rw [solve_eq r h]
  exact ⟨label_mem _ _,label_eq_iff _ _ _,(label_edge _ _ _).trans (ofLaw_arrow_iff a b),
    (label_path _ _ _).trans (ofLaw_le_iff a b)⟩

end FiniteHilbert.Calculator
