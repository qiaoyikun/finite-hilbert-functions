import FiniteHilbert.RationalAntipodal
import FiniteHilbert.AntipodalSplitting
import FiniteHilbert.BinaryIndex
import FiniteHilbert.ModelCriterion

/-! One weighted configuration works over every real subfield. Its
field of moduli is the base, but adjoining the imaginary unit is
necessary for a mark and suffices for all the marks. -/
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

structure QuadraticMarks (k : Subfield ℂ) (hd : 2 ≤ d) (u : Vec d) : Prop where
  coordinates : Set.range u ⊆ withI k
  moduli : moduliField k ((relationDiagram hd).map u) = k
  dualModuli : moduliField k ((outputDiagram hd).map u) = k
  models : HasForm (withI k) ((relationDiagram hd).map u) ∧
    HasForm (withI k) ((outputDiagram hd).map u)
  factors : ∀ t, Separates u t → ∀ i, (minpoly k (sample u t i)).natDegree = 2
  generator : ∀ t, Separates u t → ∀ i, IntermediateField.adjoin k {sample u t i} = withI k
  splitting : ∀ t, Separates u t → markField k u t (fun _ ↦ True) = withI k

theorem quadratic_marks (hd : 2 ≤ d) (hk : k ≤ realBase)
    (hc : Set.range u ⊆ withI k) (ha : FreeCorrection u)
    (ht : TrivialSymmetry u) : QuadraticMarks k hd u := by
  have hm := paired_moduli hk hc ha hd
  exact ⟨hc,hm,(moduli_eq hd _ _).trans hm,
    coordinates_models (k := (withI k).toSubfield) hd hc,
    fun _ ↦ paired_factors hk hc ha hd ht,fun _ ↦ paired_generator hk hc ha ht hd,
    fun _ hs ↦ paired_splitting hk hc ha ht hd hs ⟨⟨0,by omega⟩,trivial⟩⟩

structure QuadraticExample (k : Subfield ℂ) (hd : 2 ≤ d) (u : Vec d) : Prop
    extends QuadraticMarks k hd u where
  relation : AttainedIndex k ((relationDiagram hd).map u) 2
  output : AttainedIndex k ((outputDiagram hd).map u) 2

theorem quadratic_example (hd : 2 ≤ d) (hk : k ≤ realBase)
    (hc : Set.range u ⊆ withI k) (ha : Antipodal conjugation u)
    (ht : TrivialSymmetry u) (hs : 3 ≤ distinct u) : QuadraticExample k hd u := by
  have hm := quadratic_marks hd hk hc ha.free ht
  have hn := (ha.no_model conjugation_excludes ht hs (fixes_real_subfield hk) hd).1
  have hi := index_over hd hm.moduli.le
  rw [if_neg hn] at hi
  have hj : AttainedIndex k ((outputDiagram hd).map u) 2 := by
    change AttainedIndex k ((duality hd).dual ((relationDiagram hd).map u)) 2
    exact ⟨(dual_degrees hd k _).symm ▸ hi.attained,
      fun m h ↦ hi.divides m (by rwa [dual_degrees hd] at h)⟩
  exact ⟨hm,hi,hj⟩

theorem universal_example (hd : 2 ≤ d) (hs : 5 ≤ distinct u) (he : EvenWeights u) :
    ∃ v, SameBlocks u v ∧ (∀ k : Subfield ℂ, k ≤ realBase → QuadraticExample k hd v) ∧
      ¬ HasForm ℝ ((relationDiagram hd).map v) ∧ ¬ HasForm ℝ ((outputDiagram hd).map v) := by
  obtain ⟨_,v,h⟩ := paired_divisors hs he
  have hs' : 3 ≤ distinct v := by rw [← h.opposite.profile.1]; omega
  exact ⟨v,h.opposite,fun k hk ↦ quadratic_example hd hk (h.points₂ k) h.antipodal h.rigid₂ hs',
    h.antipodal.no_real h.rigid₂ hs' hd⟩

end FiniteHilbert.BinaryForms.Ordered
