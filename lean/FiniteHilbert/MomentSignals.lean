import FiniteHilbert.MomentAgreement
import FiniteHilbert.MarkedDiagram

/-! As polynomials the marked vectors have degree strictly less than d. -/
noncomputable section
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

open scoped Classical
variable {d j n B : ℕ} {u v : Fin d → ℂ} {H : HilbertModality.HF}

def signal (u : Fin d → ℂ) (i : Fin d) : ℂ[X] :=
  Dense.expand (RingHom.id ℂ) d (canonical d (Marked.polynomial u (u i)).coeff)

theorem signal_iff {i k : Fin d} :
    signal u i = signal v k ↔ Marked.vector u i = Marked.vector v k := by
  rw [signal,signal,Dense.expand_inj]
  exact ⟨fun h ↦ funext fun j ↦ h _ (Nat.le_of_lt_succ j.isLt),
    fun h j hj ↦ congrFun h ⟨j,Nat.lt_succ_of_le hj⟩⟩

theorem signal_degree (u : Fin d → ℂ) (i : Fin d) :
    (signal u i).natDegree ≤ d-1 := by
  let p := Marked.polynomial u (u i)
  have hr : Reads (RingHom.id ℂ) d p.coeff p := ⟨Marked.bound _ _,fun _ _ ↦ rfl⟩
  have hm := mult_pos u i
  have he : p.natDegree + mult u i = d := Marked.degree u i
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  change (Dense.expand (RingHom.id ℂ) d (canonical d p.coeff)).coeff j = 0
  rw [expand_coeff,canonical_spec,hr.last_eq,if_neg (by omega : ¬ j ≤ p.natDegree)]
  simp

def signals (u : Fin d → ℂ) := Finset.univ.image (signal u)

theorem mem_signals {p : ℂ[X]} : p ∈ signals u ↔ ∃ i, signal u i = p := by simp [signals]

theorem signals_card (u : Fin d → ℂ) : (signals u).card ≤ distinct u := by
  let f := fun z ↦ Dense.expand (RingHom.id ℂ) d (canonical d (Marked.polynomial u z).coeff)
  have he : signals u = (BinaryForms.support u).image f := by
    rw [BinaryForms.support,Finset.image_image]
    rfl
  rw [he]
  exact Finset.card_image_le


def sample (u : Fin d → ℂ) (a : ℕ) := fun i ↦ (signal u i).eval (a : ℂ)

theorem agree (D : BinaryForms.Diagram H d) (i : Fin d) (hB : (signals v).card * (d-1) ≤ B) :
    D.map u = D.map v ↔ ∀ a ≤ B, ∃ j, sample u a i = sample v a j := by
  constructor
  · intro h a _
    obtain ⟨j,hj⟩ := (Marked.compare D i).mp h
    exact ⟨j,congrArg (fun p : ℂ[X] ↦ p.eval (a : ℂ)) (signal_iff.mpr hj)⟩
  intro h
  have hm : signal u i ∈ signals v := by
    apply agree_on_grid (signal_degree u i) _ hB
    · intro a ha
      obtain ⟨j,hj⟩ := h a ha
      exact ⟨_,mem_signals.mpr ⟨j,rfl⟩,hj⟩
    · intro p hp
      obtain ⟨j,rfl⟩ := mem_signals.mp hp
      exact signal_degree v j
  obtain ⟨j,hj⟩ := mem_signals.mp hm
  exact (Marked.compare D i).mpr ⟨j,signal_iff.mp hj.symm⟩

theorem permute_samples (D : BinaryForms.Diagram H d) (he : D.map u = D.map v) :
    ∃ σ : Equiv.Perm (Fin d), ∀ a, sample u a = sample v a ∘ σ := by
  obtain ⟨σ,hs⟩ := (D.same u v).mp he
  refine ⟨σ,fun a ↦ funext fun i ↦ ?_⟩
  exact congrArg (fun p : ℂ[X] ↦ p.eval (a : ℂ))
    (signal_iff.mpr (Marked.vector_match σ hs i))

end FiniteHilbert.Moments
