import FiniteHilbert.FixedPole
import FiniteHilbert.RootOutliers
import FiniteHilbert.IndependentCross

/-! With three distinct points and trivial action of the projective
stabilizer, there is at most one possible image of an auxiliary point. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}
variable {z : ℂ}

def TrivialSymmetry (u : Vec d) : Prop :=
  ∀ π : Equiv.Perm (Fin d), u ∘ π ∈ images u → u ∘ π = u

theorem independent_symmetry (hu : IndependentSupport k u) (hs : 5 ≤ distinct u) :
    TrivialSymmetry u :=
  fun _ h ↦ funext (hu.rigid hs h)

theorem TrivialSymmetry.pointed_eq (hu : TrivialSymmetry u) (hs : 3 ≤ distinct u)
    {π : Equiv.Perm (Fin d)} (h : pointed y (u ∘ π) ∈ images (pointed x u)) : x = y := by
  rw [hu π (pointed_tail h)] at h
  have hd := distinct_le u
  let i : Fin d := ⟨0,by omega⟩
  obtain ⟨j,l,ht⟩ := triple_at hs i
  have he := images.fixed h (i := i.succ) (j := j.succ) (k := l.succ)
    (by simpa using ht) (by simp) (by simp) (by simp)
  simpa using congrFun he 0

theorem TrivialSymmetry.unique (hu : TrivialSymmetry u) (hs : 3 ≤ distinct u)
    {π ρ : Equiv.Perm (Fin d)} (h : pointed x (u ∘ π) ∈ images (pointed z v))
    (h' : pointed y (u ∘ ρ) ∈ images (pointed z v)) : x = y := by
  have he := pointed_permute (images.trans (images.inverse h) h') π.symm
  rw [show (u ∘ π) ∘ π.symm = u from funext fun i ↦ congrArg u (π.apply_symm_apply i)] at he
  exact hu.pointed_eq hs (π := π.symm.trans ρ) he

theorem TrivialSymmetry.fixed (hu : TrivialSymmetry u) (hs : 3 ≤ distinct u)
    (hx : FixedPole L u x) (hσ : Fixes L ∅ σ)
    {π : Equiv.Perm (Fin d)} (h : pointed y (u ∘ π) ∈ images (pointed (σ x) (σ ∘ u))) :
    x = y := by
  obtain ⟨ρ,hρ⟩ := hx σ hσ
  rw [pointed_map] at hρ
  exact hu.unique hs hρ h

end FiniteHilbert.BinaryForms.Ordered
