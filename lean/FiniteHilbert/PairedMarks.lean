import FiniteHilbert.RationalEntryTest
import FiniteHilbert.RationalWeights

/-! Conjugate pairs give integral forms while every marked point
still generates the same quadratic field as in the obstructed example. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}
variable {ι κ : Type}
open Complex
open Moments
local notation "ℚ₀" => RingHom.fieldRange (algebraMap ℚ ℂ)

theorem PairedDivisors.free (h : PairedDivisors u v w) : FreeCorrection v := by
  obtain ⟨π,hv,hw⟩ := h.pairing
  have hπ : v ∘ π = conjugation ∘ v := funext hv
  refine ⟨π,hπ ▸ images.refl _,fun i he ↦ ?_⟩
  have he' := (h.opposite _ _).mp ((h.ordinary _ _).mpr he)
  exact conjugation_excludes _ (he' ▸ hw i)

theorem PairedDivisors.coefficients (h : PairedDivisors u v w) (hk : k ≤ realBase) :
    coefficientField k v = k := by
  refine le_antisymm ?_ (base_le_coefficientField _ _)
  intro z hz
  apply fixed_iff_mem.mp
  intro σ hσ
  obtain ⟨π,hv,_⟩ := h.pairing
  refine ((fixes_coefficientField (u := v)).mpr ⟨hσ,?_⟩).1 z hz
  rcases two_actions hk (h.points₁ k) hσ with he|he
  · exact ⟨Equiv.refl _,he⟩
  exact ⟨π,he.trans (funext hv).symm⟩

theorem PairedDivisors.integral (h : PairedDivisors u v w) (hd : 2 ≤ d) :
    HasForm ℤ ((relationDiagram hd).map v) ∧ HasForm ℤ ((outputDiagram hd).map v) := by
  obtain ⟨_,_,_,_,hr,ho⟩ := rational_tables_of_coefficients hd (h.coefficients rational_real)
  exact ⟨hr,ho⟩

theorem PairedDivisors.fields (h : PairedDivisors u v w) (hd : 2 ≤ d)
    (hs : 3 ≤ distinct u) (hk : k ≤ realBase) :
    QuadraticMarks k hd v ∧ QuadraticExample k hd w := by
  exact ⟨quadratic_marks hd hk (h.points₁ _) h.free h.rigid₁,
    quadratic_example hd hk (h.points₂ _) h.antipodal h.rigid₂ (by rwa [← h.opposite.profile.1])⟩

end FiniteHilbert.BinaryForms.Ordered
