import FiniteHilbert.SourceQuery
import FiniteHilbert.CommonRanks
import FiniteHilbert.ScalarCommonDimension

/-! Correctness of both calculators on the sets of complex classes,
with arbitrary ground fields and complex isomorphism. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.SourceQuery
open BinaryForms.Common
open LongScalar.Common
variable {n e d : ℕ} {J : Finset ℕ}
open BinaryForms Parameters Descent
variable {H : HF} {k : Subfield ℂ} {S : Set (Classes H)}
variable {D : BinaryForms.Diagram H d} {js : List ℕ} {R : Result}
open scoped Classical

def Correct (k : Subfield ℂ) (S A : Set (Classes H)) : Result → Prop
  | .empty => A = ∅
  | .finite t => 1 ≤ t ∧ t ≤ 2 ∧ A.encard = ↑t ∧ A ⊆ S ∧
      affineDim (code '' A) = natDim 0
  | .infinite t => 0 < t ∧ Nonempty (↥A ≃ ℂ) ∧ Nonempty (↥(A ∩ S) ≃ k) ∧
      affineDim (code '' A) = natDim t

theorem binary_correct (hD : Marked.Equivariant D) (h : FieldVertices D k S)
    (hv : BinaryForms.Common.Labels d J) :
    Correct k S (sources D J) (binary d J) := by
  unfold binary
  split
  next hp =>
    obtain ⟨hw,hs⟩ := hp
    have he := BinaryForms.Common.dimension hD hv hw hs
    split
    next h₁ =>
      obtain ⟨u,hu,hq⟩ := BinaryForms.Common.singleton D hv hw h₁
      have hi : sources D J ⊆ S :=
        hq.symm ▸ Set.singleton_subset_iff.mpr (h.split (D.split_few k hu.le))
      rw [h₁] at he
      exact ⟨le_rfl,by decide,by rw [hq,Set.encard_singleton,Nat.cast_one],hi,he⟩
    next h₂ =>
      exact ⟨by omega,large_full D hv hw (by omega),large D h hv hw (by omega),he⟩
  next he =>
    exact Set.not_nonempty_iff_eq_empty.mp (mt (BinaryForms.Common.nonempty D hv).mp he)

theorem scalar_correct (he : n+2 < e) (k : Subfield ℂ) (hv : LongScalar.Common.Labels n J) :
    Correct k (LongScalar.Projection.vertices k n e) (family he J) (scalar n J) := by
  unfold scalar
  dsimp only
  split
  next hz =>
    exact Set.not_nonempty_iff_eq_empty.mp (mt (family_nonempty he hv).mp
      (by rw [hz]; exact Finset.not_nonempty_empty))
  next hn =>
    have hn' := Finset.nonempty_iff_ne_empty.mpr hn
    have hd' := LongScalar.Common.dimension he hv hn'
    split
    next hl =>
      obtain ⟨_,_,_,hi⟩ := finite_family he hv hl
      rw [Nat.sub_eq_zero_of_le hl] at hd'
      exact ⟨Finset.card_pos.mpr hn',card_candidates n J,by rw [full_size he hv,if_pos hl],
        fun _ hx ↦ (hi _ hx).extend k,hd'⟩
    next hl =>
      have hf : (family he J).Infinite := mt (finite_iff he hv).mp hl
      exact ⟨by omega,(LongScalar.Common.constructible he hv).continuum hf,
        large_family he k hv (by omega),hd'⟩

theorem binary_input (hD : Marked.Equivariant D) (h : FieldVertices D k S)
    (hR : binary? d js = some R) : Correct k S (sources D js.toFinset) R := by
  obtain ⟨_,hv,rfl⟩ := binary_ok.mp hR
  exact binary_correct hD h hv

theorem both_diagrams (hd : 2 ≤ d) (k : Subfield ℂ) (hR : binary? d js = some R) :
    Correct k (models k (relations d)) (sources (relationDiagram hd) js.toFinset) R ∧
    Correct k (models k (outputs d)) (sources (outputDiagram hd) js.toFinset) R :=
  ⟨binary_input (Marked.relation_equivariant hd) (relation_vertices hd k) hR,
   binary_input (Marked.output_equivariant hd) (output_vertices hd k) hR⟩

theorem scalar_input (he : n+2 < e) (k : Subfield ℂ) (hR : scalar? n js = some R) :
    Correct k (LongScalar.Projection.vertices k n e) (family he js.toFinset) R := by
  obtain ⟨hv,rfl⟩ := scalar_ok.mp hR
  exact scalar_correct he k hv

end FiniteHilbert.SourceQuery
