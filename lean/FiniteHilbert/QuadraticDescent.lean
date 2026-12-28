import FiniteHilbert.FixedProjection
import FiniteHilbert.SelectProducts

/-! Quadratic forms over a subfield are equivalent to fixed spaces of relations. -/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Descent
namespace FiniteHilbert.SymSq

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {n q : ℕ} {A : Projection n q} {a : Classes [1,n,q]} {k : Subfield ℂ}

theorem products_kernel {e : Vec q →ₗ[ℂ] Vec (n+q)} (he : Function.Injective e)
    (hp : ∀ σ, Fixes k ∅ σ → ∀ i j,
      twist σ _ (e (A (basis n s(i,j)))) = e (A (basis n s(i,j)))) :
    DefinedKernel k A := by
  intro σ hσ z
  have hm : (twist σ (Fin (n+q))).toLinearMap.comp (e.comp A) =
      (e.comp A).comp (twist σ _).toLinearMap := by
    apply (basis n).ext
    intro b
    refine Sym2.inductionOn b fun i j ↦ ?_
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,twist_basis_sym,hp σ hσ]
  have hz := DFunLike.congr_fun hm z
  change twist σ _ (e (A z)) = e (A (twist σ _ z)) at hz
  rw [LinearMap.mem_ker,LinearMap.mem_ker,← he.eq_iff,← hz,map_zero,
    LinearEquiv.map_eq_zero_iff,map_eq_zero_iff _ he]

theorem kernel_of_form (h : HasForm k a) :
    ∃ B : Projection n q, law B ∈ orbit a ∧ DefinedKernel k B := by
  obtain ⟨u,hu,hs⟩ := form_iff_radical_table.mp h
  rw [tablesOf_eq] at hu
  obtain ⟨β,hβ,rfl⟩ := hu
  obtain ⟨B,j,e,hb,he,hm⟩ := products_from_table (a := a) hβ
  refine ⟨B,hb,products_kernel he ?_⟩
  intro σ hσ i l
  rw [hm]
  funext r
  exact hσ.1 _ (hs (Set.mem_range_self (j i,j l,r)))

theorem form_iff_kernel :
    HasForm k a ↔ ∃ B : Projection n q, law B ∈ orbit a ∧ DefinedKernel k B :=
  ⟨kernel_of_form,by rintro ⟨_,h,g⟩; exact form_of_kernel h g⟩

end FiniteHilbert.SymSq
