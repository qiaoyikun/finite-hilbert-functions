import FiniteHilbert.AtomTargets
import FiniteHilbert.ExactCalculator

/-!
# Every induced permutation preserves the exact partition test
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Common
open scoped Classical

variable {d i j a b : ℕ}
open Presentation Parameters Descent
variable {H G : HF} {D : Diagram H d} {E : Diagram G d}
variable {k K : Subfield ℂ} {S : Set (Classes H)} {T : Set (Classes G)}
variable (h : FieldVertices D k S) (g : FieldVertices E K T)
variable (q : S ≃o T) {J : Finset ℕ}

theorem encard_code (js : List ℕ) :
    (exactSet h js.toFinset).encard = Exact.readCode (Exact.code d js) := by
  rw [Set.encard_congr (exactEquiv h _),Exact.code_correct D h]

theorem code_map (js : List ℕ) :
    Exact.readCode (Exact.code d js) =
    Exact.readCode (Exact.code d (js.map (index h g q))) := by
  have e : (js.map (index h g q)).toFinset = js.toFinset.image (index h g q) := by
    ext j
    simp
  rw [← encard_code h,← encard_code g,e,Set.encard_congr (onExact h g q _)]

end FiniteHilbert.BinaryForms.Common
