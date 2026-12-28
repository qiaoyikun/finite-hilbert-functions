import FiniteHilbert.UniquePole

/-! A twisted inversion without a fixed point obstructs unmarked
descent for a divisor with trivial projective symmetry. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}

def Antipodal (σ : ℂ ≃+* ℂ) (u : Vec d) : Prop :=
  ∃ π : Equiv.Perm (Fin d), ∀ i, u (π i) * σ (u i) = -1

def ExcludesMinusOne (σ : ℂ ≃+* ℂ) : Prop := ∀ z, z * σ z ≠ -1

theorem inversion (h : ∀ i, v i * u i = -1) : v ∈ images u := by
  apply (descent (RingHom.id ℂ) u v).mpr
  exact ⟨0,-1,1,0,by norm_num,fun i ↦ by simp [h]⟩

theorem Antipodal.matching (h : Antipodal σ u) :
    ∃ π : Equiv.Perm (Fin d), u ∘ π ∈ images (σ ∘ u) := by
  obtain ⟨π,hπ⟩ := h
  exact ⟨π,inversion hπ⟩

theorem Antipodal.moduli (h : Antipodal σ u) (hd : 2 ≤ d) (hk : Fixes k ∅ σ) :
    Fixes (moduliField k ((relationDiagram hd).map u)) ∅ σ := by
  apply fixes_moduliField.mpr
  rw [Marked.twist,(relationDiagram hd).same]
  exact ⟨hk,h.matching⟩

theorem Antipodal.exclude (h : Antipodal σ u) (hn : ExcludesMinusOne σ)
    (hu : TrivialSymmetry u) (hs : 3 ≤ distinct u) (hσ : Fixes L ∅ σ)
    (hx : x ≠ 0) : ¬ FixedPole L u x := by
  intro hp
  obtain ⟨π,hπ⟩ := h
  have he : pointed (-1 / σ x) (u ∘ π) ∈ images (pointed (σ x) (σ ∘ u)) := by
    apply inversion
    intro i
    cases i using Fin.cases with
    | zero => simpa using div_mul_cancel₀ (-1 : ℂ) (mt σ.map_eq_zero_iff.mp hx)
    | succ i => simpa using hπ i
  exact hn x ((eq_div_iff (mt σ.map_eq_zero_iff.mp hx)).mp
    (hu.fixed hs hp hσ he))

theorem Antipodal.no_model (h : Antipodal σ u) (hn : ExcludesMinusOne σ)
    (hu : TrivialSymmetry u) (hs : 3 ≤ distinct u) (hσ : Fixes L ∅ σ) (hd : 2 ≤ d) :
    ¬ HasForm L ((relationDiagram hd).map u) ∧ ¬ HasForm L ((outputDiagram hd).map u) := by
  have hr : ¬ HasForm L ((relationDiagram hd).map u) := by
    intro hf
    obtain ⟨x,hx,hp⟩ := fixed_of_model hf
    exact h.exclude hn hu hs hσ hx hp
  exact ⟨hr,mt ((duality hd).dual_form_iff L _).mp hr⟩

end FiniteHilbert.BinaryForms.Ordered
