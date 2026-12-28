import FiniteHilbert.QuaternaryDecoder
import FiniteHilbert.QuaternaryIntegralLabels

/-! Reclassification of every integer model returns its unique rational label. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

variable {A B : Gram ℚ} {x : Classes [1,4,2]} {l : Label}

theorem decode_law (h : classify A B = some l) (hx : law (complexify A B) ∈ orbit x) :
    diagram l.vertex = x :=
  (class_tensor (classify_iff.mp h) hx).mpr ⟨.refl ..,.refl ..,.refl ..,fun _ _ ↦ rfl⟩

theorem class_tables (h : classify A B = some l) (hx : law (complexify A B) ∈ orbit x)
    {y : Classes [1,4,8]} (hy : DualPair x y) :
    l.outputTable.Represents x ∧ l.relationTable.Represents y := by
  obtain rfl := decode_law h hx
  rw [hy.unique (dual_pair l.vertex)]
  exact ⟨l.output_correct,l.relation_correct⟩

def rational (M : MatrixPair) := (M.A.map (Int.cast : ℤ → ℚ),M.B.map (Int.cast : ℤ → ℚ))

theorem rational_eq (M : MatrixPair) :
    complexify (rational M).1 (rational M).2 = M.realize := by
  simp [complexify,rational,systemOf,MatrixPair.realize,overC,Gram.map]

theorem round_trip (l : Label) :
    classify (rational l.matrices).1 (rational l.matrices).2 = some l := by
  rw [classify_iff,rational_eq]
  exact l.represents

theorem image_iff : Descent.HasForm ℤ x ↔
    ∃ A B : Gram ℚ, law (complexify A B) ∈ orbit x := by
  constructor
  · intro h
    obtain ⟨l,hl,_⟩ := output_labels.mp h
    rw [← Label.output_iff.mp hl]
    exact ⟨_,_,classify_iff.mp (round_trip l)⟩
  rintro ⟨A,B,h⟩
  rw [← decode_correct h]
  exact Label.integral _ |>.1

end FiniteHilbert.Segre.Four.Probe
