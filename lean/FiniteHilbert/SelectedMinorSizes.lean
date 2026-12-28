import FiniteHilbert.LinearMinorSpace
import FiniteHilbert.MissingSizeRecords
import FiniteHilbert.UpperMinorClasses

/-! Any set containing the required sizes recognizes regular pencils. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SingularPencil FiniteHilbert.Segre.MinorSharp
namespace FiniteHilbert.SymSq.Minors

variable {n k m : ℕ} {A B : Projection n 2} {a b : Classes [1,n,2]} {S : Set ℕ}

def Selected (A B : Projection n 2) (S : Set ℕ) (w : Vec 2 ≃ₗ[ℂ] Vec 2) : Prop :=
  ∀ k ∈ S, (system A k).map (change w).toLinearMap = system B k

theorem selected_refl (he : ∀ i ∈ S, system A i = system B i) :
    Selected A B S (LinearEquiv.refl ℂ _) := by
  intro i hi
  change (system A i).map LinearMap.id = _
  rw [Submodule.map_id,he i hi]

theorem selected_iff (hn : 2 ≤ n) (hs : ∀ k, required n k → k ∈ S)
    (ha : law A ∈ orbit a) (hb : law B ∈ orbit b) (hg : b ∉ locus n) :
    a = b ↔ ∃ w, Selected A B S w := by
  rw [upper_classes ha hb hg]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w,fun k _ ↦ hw.all (mt (in_locus hb).mpr hg) k⟩
  rintro ⟨w,hw⟩
  refine ⟨w,fun k hk h2 ↦ ?_⟩
  by_cases hc : 2 ≤ k
  · exact hw k (hs k ⟨hc,hk,h2⟩)
  rw [show k = 1 by omega]
  exact linear_change (surj_of_orbit ha) (surj_of_orbit hb) w

end FiniteHilbert.SymSq.Minors
