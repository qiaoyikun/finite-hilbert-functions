import FiniteHilbert.InterpolationGraph
import FiniteHilbert.CombinedFormulas

/-!
# A single equation with polynomial outputs on each fibre

The array consists of the coefficients of a monic polynomial and
the coefficients of one decoding polynomial per output coordinate.
The same partition and the same bound work for all these coefficients.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters Polynomial
namespace FiniteHilbert.Codes

abbrev DataIndex (κ : Type) (N : ℕ) := Fin (N+1) ⊕ (κ × Fin N)

variable {ι κ : Type} {N : ℕ} {S : Set (κ → ℂ)} {k : Subfield ℂ}
  {R : Fibers.Relation ι κ}

def rootPolynomial (c : DataIndex κ N → ℂ) := fromCoeffs (c ∘ Sum.inl)

def outputPolynomial (c : DataIndex κ N → ℂ) (j : κ) :=
  fromCoeffs (fun i : Fin N ↦ c (.inr (j,i)))

def output (c : DataIndex κ N → ℂ) (t : ℂ) (j : κ) :=
  (outputPolynomial c j).eval t

structure Describes (c : DataIndex κ N → ℂ) (S : Set (κ → ℂ)) : Prop where
  monic : (rootPolynomial c).Monic
  separable : (rootPolynomial c).Separable
  degree : (rootPolynomial c).natDegree = S.ncard
  small : ∀ j, (outputPolynomial c j).degree < (S.ncard : WithBot ℕ)
  bijective : Set.BijOn (output c) {t | (rootPolynomial c).eval t = 0} S

theorem Describes.finite {c : DataIndex κ N → ℂ} (h : Describes c S) : S.Finite :=
  h.bijective.image_eq ▸ (finite_setOf_isRoot h.monic.ne_zero).image (output c)

theorem Describes.mem_iff {c : DataIndex κ N → ℂ} (h : Describes c S) (y : κ → ℂ) :
    y ∈ S ↔ ∃ t, (rootPolynomial c).eval t = 0 ∧ output c t = y := by
  rw [← h.bijective.image_eq]
  rfl

variable [Fintype κ]

def system (h : S.Finite) (N : ℕ) : DataIndex κ N → ℂ :=
  Sum.elim (fun i ↦ (equation h).coeff i.val) (interpolationList h N)

theorem root_system (h : S.Finite) (hb : S.ncard ≤ N) :
    rootPolynomial (system h N) = equation h := by
  apply fromCoeffs_eq (equation h)
  refine degree_le_natDegree.trans_lt ?_
  rw [equation_degree]
  exact_mod_cast Nat.lt_succ_of_le hb

theorem output_system (h : S.Finite) (hb : S.ncard ≤ N) :
    output (system h N) = recover h := by
  funext t j
  exact congrArg (eval t) (interpolationList_eq h hb j)

theorem system_describes (h : S.Finite) (hb : S.ncard ≤ N) :
    Describes (system h N) S := by
  refine ⟨by rw [root_system h hb]; exact equation_monic _,
    by rw [root_system h hb]; exact equation_separable _,
    by rw [root_system h hb]; exact equation_degree _,?_,?_⟩
  · intro j
    have he : outputPolynomial (system h N) j = interpolant h j := interpolationList_eq h hb j
    rw [he]
    exact interpolant_degree h j
  rw [root_system h hb,output_system h hb]
  refine ⟨fun _ ht ↦ (recover_root h ht).1,?_,?_⟩
  · intro t ht s hs he
    exact (recover_root h ht).2.symm.trans ((congrArg _ he).trans (recover_root h hs).2)
  intro x hx
  exact ⟨_,(equation_roots h _).mpr ⟨x,hx,rfl⟩,recover_linear h hx⟩

variable [Fintype ι]

theorem system_rational (h : DefinedOver k (Fibers.graph R)) (hf : ∀ u, (R u).Finite)
    (hb : ∀ u, (R u).ncard ≤ N) :
    PiecewiseRational k (fun u ↦ {system (hf u) N}) :=
  (equation_rational h hf (fun i : Fin (N+1) ↦ i.val)).pair (interpolation_rational h hf hb)

theorem polynomial_fibres (h : DefinedOver k (Fibers.graph R)) (hf : ∀ u, (R u).Finite) :
    ∃ (N : ℕ) (c : (ι → ℂ) → DataIndex κ N → ℂ),
      PiecewiseRational k (fun u ↦ {c u}) ∧ ∀ u, Describes (c u) (R u) := by
  obtain ⟨N,hN⟩ := Uniform.finite_bound h.constructible hf
  exact ⟨N,_,system_rational h hf hN,fun u ↦ system_describes (hf u) (hN u)⟩

end FiniteHilbert.Codes
