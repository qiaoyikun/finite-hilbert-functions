import FiniteHilbert.ExtraCoordinate
import FiniteHilbert.LinearCode
import FiniteHilbert.ConstructibleComposition

/-!
# One algebraic coordinate in addition to the parameters

Keep a linear parameter map with finite fibres. Add the first form
separating the coefficients over the given parameter value. This
recovers the class and its field of moduli over every base.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Projection
namespace FiniteHilbert.Parameters

structure LinearParameters (H : HF) (m : ℕ) where
  rows : Rows H m
  finite : ∀ y, {a | linearCode H rows a = y}.Finite

theorem linearParameters_iff (H : HF) (m : ℕ) :
    Nonempty (LinearParameters H m) ↔ ModalityAtMost H m := by
  rw [modality_linear_iff]
  exact ⟨fun ⟨p⟩ ↦ ⟨p.rows,p.finite⟩,fun ⟨P,h⟩ ↦ ⟨⟨P,h⟩⟩⟩

theorem code_stable (k : Subfield ℂ) (H : HF) :
    Stable k ∅ (Set.range (code (H := H))) := by
  rintro σ _ _ ⟨a,rfl⟩
  exact ⟨_,code_twist σ a⟩

theorem values_twist {ι κ : Type} [Fintype ι] (P : κ → ι → ℚ)
    (σ : ℂ ≃+* ℂ) (x : ι → ℂ) : values P (σ ∘ x) = σ ∘ values P x := by
  funext i
  simp only [values,Function.comp_apply,map_sum,map_mul,map_ratCast]

namespace LinearParameters

variable {H : HF} {m : ℕ} (p : LinearParameters H m)

def project (a : Classes H) := linearCode H p.rows a

def fibre (u : Fin m → ℂ) := {a | p.project a = u}

theorem code_finite : FiniteFibres (values p.rows) (Set.range (code (H := H))) := by
  intro u
  rw [linearCode_fibre]
  exact (p.finite u).image _

theorem uniform : ∃ B : ℕ, ∀ u, (p.fibre u).ncard ≤ B := by
  obtain ⟨B,hB⟩ := p.code_finite.uniform (values_graph _) (code_range H)
  refine ⟨B,fun u ↦ ?_⟩
  have h := hB u
  rw [linearCode_fibre,Set.ncard_image_of_injective _ code_injective] at h
  exact h

def index (u : Fin m → ℂ) : ℕ := Codes.first (p.code_finite u)

theorem index_bound (u : Fin m → ℂ) :
    p.index u ≤ (p.fibre u).ncard ^ 2 * (Fintype.card (Box (radicalDim H)) - 1) := by
  refine (Codes.first_bound (p.code_finite u)).trans ?_
  rw [linearCode_fibre,Set.ncard_image_of_injective _ code_injective]
  exact le_rfl

def lastValue (a : Classes H) := Codes.linear (p.index (p.project a)) (code a)

def encode (a : Classes H) := Codes.extend p.code_finite (code a)

theorem encode_eq (a : Classes H) : p.encode a = Line.join (p.project a) (p.lastValue a) := rfl

theorem encode_injective : Function.Injective p.encode :=
  fun _ _ h ↦ code_injective
    (Codes.extend_injective p.code_finite (Set.mem_range_self _) (Set.mem_range_self _) h)

theorem encode_twist (k : Subfield ℂ) : RespectsTwists k p.encode := by
  intro σ hσ a
  rw [encode,encode,code_twist]
  exact Codes.extend_twist _ (code_stable k H) (fun σ _ ↦ values_twist p.rows σ) σ hσ _

theorem encode_moduli (k : Subfield ℂ) (a : Classes H) :
    valueField k p.encode a = moduliField k a :=
  (p.encode_twist k).valueField_eq p.encode_injective a

theorem extend_graph : ConstructibleMap (Codes.extend p.code_finite) :=
  Codes.extend_graph (code_range H) (values_graph _) _

theorem encode_graph : ConstructibleMap (Codes.extend p.code_finite ∘ tableCode (radicalDim H)) :=
  p.extend_graph.comp (tableCode_graph _)

theorem encode_table {x : Table H} {a : Classes H} (hx : Encodes x a) :
    Codes.extend p.code_finite (tableCode _ x) = p.encode a := by
  rw [tableCode_eq hx,encode]

theorem encode_range : ConstructibleSet (Set.range p.encode) := by
  rw [show p.encode = Codes.extend p.code_finite ∘ code from rfl,Set.range_comp]
  exact p.extend_graph.image (code_range H)

theorem encode_rank (k : Subfield ℂ) (a : Classes H) :
    trSize k (Set.range (p.project a)) = count k a :=
  linearCode_rank p.finite k a

end LinearParameters

end FiniteHilbert.Parameters
