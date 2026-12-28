import FiniteHilbert.QuaternaryOptimal
import FiniteHilbert.QuaternarySuborders

/-! Verified depth-test reports for the two quaternary diagrams. -/
open HilbertModality FiniteHilbert.Calculator FiniteHilbert.Diagrams
open FiniteHilbert.Terminal
open FiniteHilbert.BinaryForms (subdiagram)
namespace FiniteHilbert.Segre.Four.Sample

inductive Mode
  | free
  | lower
  | named
  deriving DecidableEq

def panel : Mode → ℕ → List Label
  | .free => labelsFor false
  | .lower => labelsFor true
  | .named => sample

def panelSize : Mode → ℕ → ℕ
  | .free => sizeFor false
  | .lower => sizeFor true
  | .named => fun m ↦ m + 21

theorem panel_size (a : Mode) (n : ℕ) :
    (panel a n).Nodup ∧ (panel a n).length = panelSize a n := by
  cases a
  · exact lengths _ _
  · exact lengths _ _
  exact sample_spec _

variable {H : HF} (P : Panel H) {S : Set (Classes H)}
variable {a : Mode} {n : ℕ} {l b : Label}

theorem panel_closed (h : a ≠ .free ∨ n ≠ 1) : IsLowerSet (realize P (panel a n)) := by
  cases a with
  | lower => exact (optimal P true n).2.2.1 rfl
  | named => exact sample_closed P _
  | free =>
    match n with
    | 0 => intro x y _ hx; simp [realize,panel,labelsFor] at hx
    | 1 => simp at h
    | m + 2 => exact sample_closed P _

include P in
theorem panel_targets (h : a ≠ .free ∨ n ≠ 1) (hl : l ∈ panel a n) (hb : b ∈ l.targets) :
    b ∈ panel a n := Label.all_targets P (panel_closed P h) hl hb

theorem panel_row (hl : l ∈ panel a n) :
    l.dims H = dimensionsOf (P.labels l.vertex) ∧
      l.targets.Nodup ∧ (l.inherited (panel a n)).Nodup ∧ (l.coversIn (panel a n)).Nodup ∧
      (∀ x, Arrow (P.labels l.vertex) x ↔ ∃ b ∈ l.targets, x = P.labels b.vertex) ∧
      (∀ x, x ∈ realize P (panel a n) ∧ Arrow (P.labels l.vertex) x ↔
        ∃ b ∈ l.inherited (panel a n), x = P.labels b.vertex) ∧
      (∀ x : realize P (panel a n), Arrow (⟨P.labels l.vertex,(Label.mem_realize P).mpr hl⟩ :
          realize P (panel a n)) x ↔ ∃ b ∈ l.coversIn (panel a n), x.val = P.labels b.vertex) :=
  ⟨l.dims_correct P,l.distinct_targets.1,(l.distinct_rows _).1,(l.distinct_rows _).2,
    l.targets_correct P,l.inherited_correct P,Label.coversIn_correct P hl⟩

end FiniteHilbert.Segre.Four.Sample
