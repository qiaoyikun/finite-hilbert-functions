import FiniteHilbert.PairedMarks

/-! At any separating evaluations the two weighted root sets have
the same permutation representation, even on every multiplicity row. -/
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
variable {t r : ℕ} {i j : Fin d}

theorem PairedDivisors.action (h : PairedDivisors u v w)
    (σ : ℂ ≃+* ℂ) (t r : ℕ) :
    ∃ π : Equiv.Perm (Fin d), (∀ i, σ (sample v t i) = sample v t (π i)) ∧
      ∀ i, σ (sample w r i) = sample w r (π i) := by
  have hm {z : Vec d} (hz : Set.range z ⊆ withI ⊥) (s : ℕ) (i : Fin d) :
      sample z s i ∈ withI ⊥ :=
    sample_of_coordinates (k := (withI ⊥).toSubfield) hz s i
  rcases acts_on_withI bot_le (fixes_prime σ) with hs|hs
  · exact ⟨Equiv.refl _,fun i ↦ hs _ (hm (h.points₁ _) t i),
      fun i ↦ hs _ (hm (h.points₂ _) r i)⟩
  obtain ⟨π,hv,hw⟩ := h.pairing
  have hv' : v ∘ π ∈ images (conjugation ∘ v) := by
    rw [show v ∘ π = conjugation ∘ v from funext hv]
    exact images.refl _
  have hw' : w ∘ π ∈ images (conjugation ∘ w) := inversion hw
  refine ⟨π,fun i ↦ ?_,fun i ↦ ?_⟩
  · rw [hs _ (hm (h.points₁ _) t i)]
    exact sample_of_vector _ ((Marked.vector_map _ _ _).symm.trans (Marked.vector_match π hv' i))
  rw [hs _ (hm (h.points₂ _) r i)]
  exact sample_of_vector _ ((Marked.vector_map _ _ _).symm.trans (Marked.vector_match π hw' i))

theorem rigid_sample (h : TrivialSymmetry v) (ht : Separates v t) (i j : Fin d) :
    sample v t i = sample v t j ↔ v i = v j := by
  rw [separates_iff ht]
  constructor
  · intro he
    obtain ⟨π,hπ,rfl⟩ := Marked.same_vector.mp he
    exact (congrFun (h π hπ) i).symm
  intro he
  rw [Marked.vector,Marked.vector,he]

theorem PairedDivisors.same_samples (h : PairedDivisors u v w)
    (ht : Separates v t) (hr : Separates w r) (i j : Fin d) :
    sample v t i = sample v t j ↔ sample w r i = sample w r j := by
  rw [rigid_sample h.rigid₁ ht,rigid_sample h.rigid₂ hr,← h.ordinary,← h.opposite]

/-- The values of the two separating equations may differ. The bijection
preserves weights and is equivariant for all automorphisms of the field. -/
def SameRootAction (v w : Vec d) (t r : ℕ) : Prop :=
  ∃ f : ℂ → ℂ, (∀ i, f (sample v t i) = sample w r i) ∧
    Set.BijOn f {z | Moments.value (packet v t) z = 0} {z | Moments.value (packet w r) z = 0} ∧
    (∀ (σ : ℂ ≃+* ℂ) z, Moments.value (packet v t) z = 0 → f (σ z) = σ (f z)) ∧
    ∀ (P : ℕ → Prop) z, Moments.value (packet v t) z = 0 →
      (z ∈ piece v t P ↔ f z ∈ piece w r P)

theorem PairedDivisors.equivariant (h : PairedDivisors u v w)
    (ht : Separates v t) (hr : Separates w r) : SameRootAction v w t r := by
  have hf : Function.FactorsThrough (sample w r) (sample v t) :=
    fun i j ↦ (h.same_samples ht hr i j).mp
  obtain ⟨f,he⟩ := (Function.factorsThrough_iff _).mp hf
  have hfi (i) : f (sample v t i) = sample w r i := (congrFun he i).symm
  refine ⟨f,hfi,⟨?_,?_,?_⟩,?_,?_⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := (value_packet v t z).mp hz
    exact (value_packet _ _ _).mpr ⟨i,(hfi i).symm⟩
  · intro z hz y hy hzy
    obtain ⟨i,rfl⟩ := (value_packet v t z).mp hz
    obtain ⟨j,rfl⟩ := (value_packet v t y).mp hy
    rw [hfi,hfi] at hzy
    exact (h.same_samples ht hr i j).mpr hzy
  · intro z hz
    obtain ⟨i,rfl⟩ := (value_packet w r z).mp hz
    exact ⟨_,(value_packet _ _ _).mpr ⟨i,rfl⟩,hfi i⟩
  · intro σ z hz
    obtain ⟨i,rfl⟩ := (value_packet _ _ _).mp hz
    obtain ⟨π,hπ,hπ'⟩ := h.action σ t r
    rw [hπ,hfi,hfi,hπ']
  · intro P z hz
    obtain ⟨i,rfl⟩ := (value_packet _ _ _).mp hz
    have hm : mult v i = mult w i := by
      have hb : block v i = block w i := by
        ext j
        rw [mem_block,mem_block,← h.ordinary,← h.opposite]
      rw [mult,mult,hb]
    rw [hfi,piece_sample ht,piece_sample hr,hm]

theorem same_action_opposite_descent (hd : 2 ≤ d) (hs : 5 ≤ distinct u) (he : EvenWeights u) :
    ∃ v w, SameBlocks u v ∧ SameBlocks u w ∧ TrivialSymmetry v ∧ TrivialSymmetry w ∧
      (∀ k : Subfield ℂ, k ≤ realBase → QuadraticMarks k hd v ∧ QuadraticExample k hd w) ∧
      (∀ t r, Separates v t → Separates w r → SameRootAction v w t r) ∧
      HasForm ℤ ((relationDiagram hd).map v) ∧ HasForm ℤ ((outputDiagram hd).map v) ∧
      ¬ HasForm ℝ ((relationDiagram hd).map w) ∧ ¬ HasForm ℝ ((outputDiagram hd).map w) := by
  obtain ⟨v,w,h⟩ := paired_divisors hs he
  have hs' : 3 ≤ distinct w := by rw [← h.opposite.profile.1]; omega
  exact ⟨v,w,h.ordinary,h.opposite,h.rigid₁,h.rigid₂,fun _ ↦ h.fields hd (by omega),
    fun _ _ ↦ h.equivariant,(h.integral hd).1,(h.integral hd).2,
    h.antipodal.no_real h.rigid₂ hs' hd⟩

end FiniteHilbert.BinaryForms.Ordered
