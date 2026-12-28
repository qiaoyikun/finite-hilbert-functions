import FiniteHilbert.PolynomialLawLine
import HilbertModality.Pencil
import FiniteHilbert.SharpPencilFibers
import FiniteHilbert.AffinePencilLine

/-! Two whole affine lines of actual laws and their common modality lower bound. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Four.Chart

theorem diagonal_line :
    LawFamily [1,4,2] (Set.univ : Set (Vec 1)) (fun z ↦ family (z 0)) :=
  line_family (H := [1,4,2]) (f := family) family_mem family_poly (fun β ↦ (six_bound β).2.2.1)

theorem companion_line :
    LawFamily [1,4,2] (Set.univ : Set (Vec 1)) (fun z ↦ Pencil.law (z 0)) :=
  line_family (H := [1,4,2]) (f := Pencil.law) Pencil.law_mem Pencil.law_poly
    (fun β ↦ (six_bound β).1)

theorem line_lower : ModalityAtLeast [1,4,2] 1 := line_modality diagonal_line

theorem line_infinite : ¬ FinitelyManyClasses [1,4,2] :=
  fun h ↦ (finitelyManyClasses_iff_not_one _).mp h (line_modality companion_line)

end FiniteHilbert.Segre.Four.Chart
