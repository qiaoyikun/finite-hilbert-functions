import FiniteHilbert.ExactDimension
import FiniteHilbert.SourceQueryProof

/-!
# Counting the classes with exactly the given lower covers

This query concerns the stratum with at least three support points.
The empty list therefore has no solutions.
-/

open HilbertModality
namespace FiniteHilbert.SourceQuery

open BinaryForms Parameters Descent
variable {H : HF} {k : Subfield ℂ} {S : Set (Classes H)}
variable {d : ℕ} {D : BinaryForms.Diagram H d} {js : List ℕ} {R : Result}

def binaryExact (d : ℕ) (js : List ℕ) : Result :=
  let b := Exact.best d js
  if 3 ≤ b then
    if b = 3 then .finite 1 else .infinite (b - 3)
  else .empty

def binaryExact? (d : ℕ) (js : List ℕ) : Option Result :=
  if 2 ≤ d ∧ ∀ j ∈ js, 1 ≤ j ∧ j ≤ d/2 then some (binaryExact d js) else none

theorem binaryExact_ok : binaryExact? d js = some R ↔
    2 ≤ d ∧ Common.Labels d js.toFinset ∧ binaryExact d js = R := by
  simp [binaryExact?,Common.Labels,Valid,and_assoc]

theorem binaryExact_reject : binaryExact? d js = none ↔
    d < 2 ∨ ∃ j ∈ js, j = 0 ∨ d/2 < j := by
  rw [← binary_reject]
  simp [binaryExact?,binary?]

theorem binaryExact_correct (hD : Marked.Equivariant D) (h : FieldVertices D k S) :
    Correct k S (Exact.sources D js.toFinset) (binaryExact d js) := by
  simp only [binaryExact]
  split
  next hb =>
    have he := Exact.dimension hD hb
    have hv : Common.Labels d js.toFinset := by
      obtain ⟨u,hu,_⟩ := Exact.maximum D hb
      obtain ⟨hs,hj⟩ := (Exact.map_mem D).mp hu
      exact hj ▸ Exact.valid_sizes hs
    split
    next h₃ =>
      have h₄ : ¬ Exact.Fits d js.toFinset 4 :=
        mt (Exact.best_iff (by decide)).mpr (by omega)
      refine ⟨le_rfl,by decide,?_,?_,by rw [h₃] at he; exact he⟩
      · obtain ⟨a,_,ha⟩ := Exact.small D (Common.all_vertices D).split
          ((Exact.best_iff (by decide)).mp hb) h₄
        simp only [Set.inter_univ] at ha
        rw [ha,Set.encard_singleton,Nat.cast_one]
      · rintro _ ⟨u,rfl,h₁,h₂⟩
        exact h.split (D.split_few k
          (Exact.forced D h₄ ((Exact.map_mem D).mpr ⟨h₁,h₂⟩)).le)
    next h₃ =>
      have hf : Exact.Fits d js.toFinset 4 := (Exact.best_iff (by decide)).mp (by omega)
      have hi : (Exact.sources D js.toFinset).Infinite := by
        obtain ⟨f⟩ := Exact.large D h hf
        exact (Set.infinite_coe_iff.mp (f.infinite_iff.mpr inferInstance)).mono Set.inter_subset_left
      exact ⟨by omega,(Exact.constructible D hv).continuum hi, Exact.large D h hf, he⟩
  next hb =>
    exact Set.not_nonempty_iff_eq_empty.mp (mt (Exact.nonempty D).mp
      (mt (Exact.best_iff (by decide)).mpr hb))

theorem exact_diagrams (hd : 2 ≤ d) (k : Subfield ℂ) (hR : binaryExact? d js = some R) :
    Correct k (models k (relations d)) (Exact.sources (relationDiagram hd) js.toFinset) R ∧
    Correct k (models k (outputs d)) (Exact.sources (outputDiagram hd) js.toFinset) R := by
  obtain ⟨_,_,rfl⟩ := binaryExact_ok.mp hR
  exact ⟨binaryExact_correct (Marked.relation_equivariant hd) (relation_vertices hd k),
    binaryExact_correct (Marked.output_equivariant hd) (output_vertices hd k)⟩

end FiniteHilbert.SourceQuery
