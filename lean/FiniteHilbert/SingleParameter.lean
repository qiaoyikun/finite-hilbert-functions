import FiniteHilbert.GenericFibre
import FiniteHilbert.AlgebraicPoints

/-!
# A scalar parameter for modality one

One rational linear form on the invariant coefficients suffices
for all classes, with a single finite bound on the fibre sizes.
Its values miss at most finitely many complex numbers.
-/

noncomputable section
open HilbertModality FiniteHilbert.Projection
namespace FiniteHilbert.Parameters

variable {H : HF} {P : Rows H 1} {k : Subfield ℂ} {t : ℂ}

def scalar (H : HF) (P : Rows H 1) (a : Classes H) : ℂ := linearCode H P a 0

theorem scalar_eq (H : HF) (P : Rows H 1) (a : Classes H) :
    scalar H P a = ∑ j, (P 0 j : ℂ) * code a j := rfl

theorem scalar_fibre (H : HF) (P : Rows H 1) (y : Fin 1 → ℂ) :
    {a | linearCode H P a = y} = {a | scalar H P a = y 0} := by
  ext a
  simp only [Set.mem_setOf_eq,funext_iff,Fin.forall_fin_one,scalar]

theorem linearCode_range (H : HF) {m : ℕ} (P : Rows H m) :
    ConstructibleSet (Set.range (linearCode H P)) := by
  rw [show linearCode H P = values P ∘ code from rfl,Set.range_comp]
  exact values_image P (code_range H)

theorem scalar_finite_aux (hf : ∀ t, {a | scalar H P a = t}.Finite) :
    ∀ y, {a | linearCode H P a = y}.Finite := fun y ↦ by rw [scalar_fibre]; exact hf _

theorem scalar_cofinite_iff (hf : ∀ t, {a | scalar H P a = t}.Finite) :
    (Set.range (scalar H P))ᶜ.Finite ↔ ModalityAtLeast H 1 := by
  have hc := linearCode_range H P
  have he : Set.range (scalar H P) =
      (fun x ↦ x 0) '' Set.range (linearCode H P) :=
    Set.range_comp (fun x : Fin 1 → ℂ ↦ x 0) (linearCode H P)
  rw [← code_modality,← linearCode_dim (scalar_finite_aux hf),positive_dimension_iff hc,he]
  refine ⟨fun h ↦ Set.Infinite.of_image _ (Set.infinite_of_finite_compl h),?_⟩
  intro h
  obtain ⟨i,hi⟩ := cofinite_coordinate hc h
  rwa [Fin.eq_zero i] at hi

theorem modality_one_scalar (H : HF) :
    ModalityExactly H 1 ↔ ∃ (P : Rows H 1) (N : ℕ), (Set.range (scalar H P))ᶜ.Finite ∧
      ∀ t, {a | scalar H P a = t}.Finite ∧ {a | scalar H P a = t}.ncard ≤ N := by
  constructor
  · intro h
    obtain ⟨P,N,hP⟩ := (modality_bounded_iff H 1).mp h.2
    have hf (t : ℂ) : {a | scalar H P a = t}.Finite ∧ {a | scalar H P a = t}.ncard ≤ N := by
      simpa only [scalar_fibre] using hP (fun _ ↦ t)
    exact ⟨P,N,(scalar_cofinite_iff (fun t ↦ (hf t).1)).mpr h.1,hf⟩
  rintro ⟨P,_,hc,hP⟩
  have hf := fun t ↦ (hP t).1
  exact ⟨(scalar_cofinite_iff hf).mp hc,
    (modality_linear_iff H 1).mpr ⟨P,scalar_finite_aux hf⟩⟩

theorem scalar_zero_iff (hf : ∀ t, {a | scalar H P a = t}.Finite)
    (k : Subfield ℂ) (a : Classes H) :
    count k a = 0 ↔ IsAlgebraic k (scalar H P a) := by
  rw [← linearCode_rank (scalar_finite_aux hf),trSize_zero_iff k (Set.finite_range _),
    Set.range_subset_iff,Fin.forall_fin_one]
  exact mem_algebraic_iff k

theorem scalar_one_iff (hf : ∀ t, {a | scalar H P a = t}.Finite)
    (k : Subfield ℂ) (a : Classes H) :
    count k a = 1 ↔ Transcendental k (scalar H P a) := by
  have hu := tuple_rank_le k (linearCode H P a)
  rw [linearCode_rank (scalar_finite_aux hf)] at hu
  rw [Transcendental,← scalar_zero_iff hf]
  omega

theorem scalar_top_orbits (hf : ∀ t, {a | scalar H P a = t}.Finite)
    (ht : Transcendental k t) :
    orbitsAt k H 1 = classOrbit k '' {a | scalar H P a = t} := by
  have hi : AlgebraicIndependent k (fun _ : Fin 1 ↦ t) := by
    rw [← tuple_rank_iff,Set.range_const,show ({t} : Set ℂ) = insert t ∅ by simp,
      trSize_insert_new k Set.finite_empty (mt (mem_algebraic_iff k).mp ht),trSize_empty]
  rw [(linearCode_respects k H P).top_orbits (scalar_finite_aux hf) hi,scalar_fibre]

end FiniteHilbert.Parameters
