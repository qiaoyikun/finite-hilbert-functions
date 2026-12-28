import FiniteHilbert.QuadraticDescent
import FiniteHilbert.ConjugateDual

/-! Quadratic polar duality preserves fields of definition, even over nonclosed subfields. -/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Descent
namespace FiniteHilbert.SymSq

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {n q : ℕ} {A : Projection n q} {a : Classes [1,n,q]} {k : Subfield ℂ}

variable {r : ℕ} {b : Classes [1,n,r]} {B : Projection n r}

theorem DualPair.sum (h : DualPair a b) : q + r = monomialCount n 2 := by
  obtain ⟨C,D,hc,hd,he⟩ := h
  have h₁ := ker_dim (surj_of_orbit hc)
  have h₂ := ker_dim (surj_of_orbit hd)
  rw [he] at h₂
  have h₃ := dim_perp (LinearMap.ker C)
  omega

theorem DualPair.other (h : DualPair a b) (ha : law A ∈ orbit a)
    (hb : Function.Surjective B) (he : LinearMap.ker B = perp (LinearMap.ker A)) :
    law B ∈ orbit b := by
  obtain ⟨C,D,hc,hd,hl⟩ := h
  obtain ⟨g,hg⟩ := ker_of_orbit (surj_of_orbit ha) (lawOrbit_trans (lawOrbit_symm ha) hc)
  apply lawOrbit_trans hd
  apply orbit_of_ker (surj_of_orbit hd) hb (transpose g)
  intro w
  rw [← LinearMap.mem_ker,← LinearMap.mem_ker,he,hl]
  exact perp_act_iff g hg w

theorem DefinedKernel.perp_of (h : DefinedKernel k A)
    (he : LinearMap.ker B = perp (LinearMap.ker A)) : DefinedKernel k B := by
  intro σ hσ z
  have he' : LinearMap.ker (twistProjection σ A) = LinearMap.ker A := by
    ext w
    obtain ⟨w,rfl⟩ := (twist σ _).surjective w
    rw [twist_ker,h σ hσ]
  rw [he]
  simpa only [he'] using twist_perp σ A z

theorem DualPair.form (h : DualPair a b) (ha : HasForm k a) : HasForm k b := by
  obtain ⟨A,hA,hk⟩ := kernel_of_form ha
  obtain ⟨B,hB,he⟩ := perp_projection (surj_of_orbit hA) h.sum
  exact form_of_kernel (h.other hA hB he) (hk.perp_of he)

theorem DualPair.form_iff (h : DualPair a b) (k : Subfield ℂ) :
    HasForm k a ↔ HasForm k b := ⟨h.form,h.symm.form⟩

end FiniteHilbert.SymSq
