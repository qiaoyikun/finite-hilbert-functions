import FiniteHilbert.FormTransport
import FiniteHilbert.FrameDescent
import FiniteHilbert.OperatorField
import FiniteHilbert.FreshMatrix

/-!
# Single equations in a stabilizing eigenspace

For a line of relations, fix the stabilizing matrix first. The line
lies in one eigenspace. Its eigenvalue is algebraic over the matrix
entries, and its choice costs at most the projective dimension there.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
open FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Flow

variable {H : HF} {r : ℕ}

variable {a : Space H}
variable {T : Square (embDim H)}

theorem equation_space (h : Shape H 1) (ht : T ∈ stabilizer a) :
    ∃ t : ℂ, (induced h.degree T).HasEigenvalue t ∧
      relations a ≤ (induced h.degree T).eigenspace t := by
  letI := Fintype.ofEquiv _ (multisetEquiv (embDim H) (lastDegree H))
  obtain ⟨b₀,_,_,_⟩ := Coordinates.normalized_basis (formCoeffs _ _)
    (coeffs_injective _ _) (relations a)
  let b := b₀.reindex (finCongr (relations_dim h a))
  obtain ⟨B,hb⟩ := frame_solution h b ht
  let t := B 0 0
  have he : relations a ≤ (induced h.degree T).eigenspace t := by
    rw [← frame_span b]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    apply Module.End.mem_eigenspace_iff.mpr
    apply Subtype.ext
    have hv := hb 0
    rw [Fin.sum_univ_one] at hv
    exact hv
  refine ⟨t,?_,he⟩
  intro hz
  change (induced h.degree T).eigenspace t = ⊥ at hz
  have hw := Submodule.finrank_mono he
  rw [relations_dim h,hz,finrank_bot] at hw
  omega

theorem plane_in_eigenspace (h : Shape H 1) (k : Subfield ℂ) (ht : T ∈ stabilizer a) :
    ∃ (t : ℂ) (Z : Set ℂ), Z.Finite ∧
      Z.ncard + 1 ≤ finrank ℂ ((induced h.degree T).eigenspace t) ∧
      ∀ σ, Fixes (fieldOf k (entries T)) Z σ → twistPoint σ a = a := by
  obtain ⟨t,he,hi⟩ := equation_space h ht
  letI := Fintype.ofEquiv _ (multisetEquiv (embDim H) (lastDegree H))
  let C := formTransport (embDim H) (lastDegree H)
  have hm : ∀ σ, Fixes k (entries T) σ → C.commutes (induced h.degree T) σ :=
    fun σ hσ ↦ induced_commutes h.degree T σ (fun i j ↦ hσ.2 _ ⟨(i,j),rfl⟩)
  have hc := C.eigen_field hm he
  obtain ⟨Z,hz,hs,hf⟩ := C.flag_cost bot_le hi
  rw [relations_dim h,finrank_bot,Nat.sub_zero,one_mul] at hs
  have hp := Submodule.finrank_mono hi
  rw [relations_dim h] at hp
  refine ⟨t,Z,hz,by omega,fun σ hσ ↦ stable_relations h (hf σ ?_ ?_ hσ.2)⟩
  · intro v hv
    rw [Submodule.mem_bot] at hv
    rw [hv,Submodule.mem_bot]
    apply C.injective
    funext i
    rw [C.coord,map_zero,Pi.zero_apply,map_zero]
  intro v hv
  have hh : Fixes k (entries T) σ :=
    ⟨fun z h ↦ hσ.1 z (base_le k _ h),fun z h ↦ hσ.1 z (subset_fieldOf k _ h)⟩
  rw [Module.End.mem_eigenspace_iff,← hm σ hh v,Module.End.mem_eigenspace_iff.mp hv,
    C.scalar_action,hσ.1 _ hc]

end FiniteHilbert.Terminal.Flow
