import FiniteHilbert.MarkedDiagram
import FiniteHilbert.BinarySplitInput
import FiniteHilbert.BinaryConjugation
import FiniteHilbert.VectorCode

/-! Conjugating a form conjugates all its marked vectors. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms.Marked

variable {d : ℕ} {u v : Vec d} {a b : ℂ} {p q : ℂ[X]}

open FiniteHilbert.Parameters FiniteHilbert.Codes
variable (σ : ℂ ≃+* ℂ)

theorem polynomial_map (u : Vec d) (a : ℂ) :
    (polynomial u a).map σ.toRingHom = polynomial (σ ∘ u) (σ a) := by
  simp [polynomial,Polynomial.map_prod]

theorem normalize_map (u : Vec d) (a : ℂ) :
    normalize d (polynomial (σ ∘ u) (σ a)) = σ ∘ normalize d (polynomial u a) := by
  have he : (polynomial (σ ∘ u) (σ a)).coeff =
      σ.toRingHom ∘ (polynomial u a).coeff := by
    funext j
    rw [← polynomial_map,coeff_map]
    rfl
  funext j
  simp only [normalize,he,Dense.canonical_map,Function.comp_apply]
  rfl

theorem vector_map (u : Vec d) (i : Fin d) :
    vector (σ ∘ u) i = σ ∘ vector u i :=
  normalize_map σ u (u i)

theorem mult_map (u : Vec d) (i : Fin d) :
    mult (σ ∘ u) i = mult u i := by
  have he : block (σ ∘ u) i = block u i := by
    ext j
    simp
  rw [mult,he]
  rfl

theorem vectors_map (u : Vec d) (P : ℕ → Prop) :
    vectors (σ ∘ u) P = (vectors u P).map (Codes.mapVector σ.toRingHom) := by
  ext x
  simp only [mem_vectors,mult_map,vector_map,Finset.mem_map]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨_,⟨i,h,rfl⟩,rfl⟩
  rintro ⟨_,⟨i,h,rfl⟩,rfl⟩
  exact ⟨i,h,rfl⟩

theorem twist (hd : 2 ≤ d) (u : Vec d) :
    twistOrder σ _ ((relationDiagram hd).map u) = (relationDiagram hd).map (σ ∘ u) := by
  have h : atRelation hd (splitParameters u) = (relationDiagram hd).map u :=
    (split_vertices hd (RingHom.id ℂ) u).1
  rw [← h,twist_relation]
  exact (split_vertices hd σ.toRingHom u).1

theorem twist_other (hd : 2 ≤ d) (u : Vec d) :
    twistOrder σ _ ((outputDiagram hd).map u) = (outputDiagram hd).map (σ ∘ u) := by
  rw [output_vertex,← twist_dual hd,twist σ hd,output_vertex]

end FiniteHilbert.BinaryForms.Marked
