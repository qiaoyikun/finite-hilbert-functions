import FiniteHilbert.AlgebraicVariation
import HilbertModality.KrullAffine
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Generic rank of a polynomial map

Choose a transcendence basis of the coordinate algebra, then a
transcendence basis of the parameter ring over it. The former gives
an upper bound on the differential rank. The latter bounds its nullity.
-/

noncomputable section
open HilbertModality Algebra Module
namespace FiniteHilbert.Tangent

variable {ι κ τ R A : Type}

theorem uniform_basis [CommRing R] [Nontrivial R] [CommRing A] [IsDomain A] [CharZero A]
    [Algebra R A] [Finite κ] (φ : A →+* Polys ι) (hi : Function.Injective φ)
    {b : τ → A} (hb : IsTranscendenceBasis R b) (f : κ → A) :
    ∃ q : Polys ι, q ≠ 0 ∧ ∀ x, MvPolynomial.eval x q ≠ 0 → ∀ h : ι → ℂ,
      (∀ c : R, direction x h (φ (algebraMap R A c)) = 0) →
      (∀ j, direction x h (φ (b j)) = 0) →
      ∀ i, direction x h (φ (f i)) = 0 := by
  obtain ⟨q,hq,h⟩ := uniform_algebraic (R := adjoin R (Set.range b)) φ hi
    (fun i ↦ hb.isAlgebraic.1 (f i))
  refine ⟨q,hq,fun x hx v hc hb' ↦ h x hx v ?_⟩
  intro c
  exact direction_adjoin φ x v c.property hc (by rintro _ ⟨j,rfl⟩; exact hb' j)

abbrev coords (F : κ → Polys ι) : Subalgebra ℂ (Polys ι) :=
  adjoin ℂ (Set.range F)

variable (F : κ → Polys ι)

theorem coords_finite [Finite κ] : Algebra.FiniteType ℂ (coords F) := by
  rw [coords,adjoin_range_eq_range_aeval]
  exact Algebra.FiniteType.of_surjective inferInstance _
    (AlgHom.rangeRestrict_surjective (MvPolynomial.aeval F))

theorem kills_coords (x h : ι → ℂ) (hv : h ∈ LinearMap.ker (differential F x)) :
    ∀ c : coords F, direction x h c.val = 0 := by
  intro c
  refine direction_adjoin (RingHom.id _) x h c.property (fun c ↦ direction_C x h c) ?_
  rintro _ ⟨j,rfl⟩
  exact (mem_ker x h F).mp hv j

variable [Fintype ι] [Finite κ]

theorem bound_rank [Fintype τ] {b : τ → coords F}
    (hb : IsTranscendenceBasis ℂ b) :
    ∃ q : Polys ι, q ≠ 0 ∧ ∀ x, MvPolynomial.eval x q ≠ 0 →
      finrank ℂ (LinearMap.range (differential F x)) ≤ Fintype.card τ := by
  let f : κ → coords F := fun j ↦ ⟨F j,subset_adjoin (Set.mem_range_self j)⟩
  obtain ⟨q,hq,h⟩ := uniform_basis (coords F).val.toRingHom Subtype.val_injective hb f
  refine ⟨q,hq,fun x hx ↦ ?_⟩
  let B := fun i ↦ (b i).val
  have hk : LinearMap.ker (differential B x) ≤ LinearMap.ker (differential F x) := by
    intro v hv
    exact (mem_ker x v F).mpr (h x hx v (fun c ↦ direction_C x v c) ((mem_ker x v B).mp hv))
  have := Submodule.finrank_mono hk
  have := (differential F x).finrank_range_add_finrank_ker
  have := (differential B x).finrank_range_add_finrank_ker
  have := Submodule.finrank_le (LinearMap.range (differential B x))
  rw [finrank_pi] at this
  omega

omit [Finite κ] in
theorem bound_nullity [Fintype τ] {b : τ → Polys ι}
    (hb : IsTranscendenceBasis (coords F) b) :
    ∃ q : Polys ι, q ≠ 0 ∧ ∀ x, MvPolynomial.eval x q ≠ 0 →
      finrank ℂ (LinearMap.ker (differential F x)) ≤ Fintype.card τ := by
  obtain ⟨q,hq,h⟩ := uniform_basis (RingHom.id _) Function.injective_id hb
    (MvPolynomial.X (R := ℂ))
  refine ⟨q,hq,fun x hx ↦ ?_⟩
  let L := (differential b x).domRestrict (LinearMap.ker (differential F x))
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hh := h x hx v.val (kills_coords F x v.val v.property)
      ((mem_ker x v.val b).mp (LinearMap.mem_ker.mpr hv))
    exact Subtype.ext (funext fun i ↦ (direction_X x v.val i).symm.trans (hh i))
  simpa only [finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

/-- The rank is the dimension of the coordinate algebra on a nonempty
principal open subset of the parameter space. -/
theorem generic_rank :
    ∃ q : Polys ι, q ≠ 0 ∧ ∀ x, MvPolynomial.eval x q ≠ 0 →
      ringKrullDim (coords F) =
        natDim (finrank ℂ (LinearMap.range (differential F x))) := by
  classical
  letI := coords_finite F
  obtain ⟨n,hd,hn⟩ := krull_trdeg (coords F)
  obtain ⟨τ,b,hb⟩ := exists_isTranscendenceBasis' ℂ (coords F)
  obtain ⟨σ,c,hc⟩ := exists_isTranscendenceBasis' (coords F) (Polys ι)
  have he : Cardinal.mk τ + Cardinal.mk σ = ↑(Fintype.card ι) := by
    rw [hb.cardinalMk_eq_trdeg,hc.cardinalMk_eq_trdeg,trdeg_add_eq ℂ (coords F)]
    exact (MvPolynomial.trdeg_of_isDomain.trans (Cardinal.lift_id _)).trans
      (Cardinal.mk_fintype ι)
  have ht : Finite τ := Cardinal.mk_lt_aleph0_iff.mp
    (Cardinal.lt_aleph0.mpr ⟨n,hb.cardinalMk_eq_trdeg.trans hn⟩)
  have hu : Finite σ := Cardinal.mk_lt_aleph0_iff.mp
    (lt_of_le_of_lt (le_add_self.trans_eq he) (Cardinal.lt_aleph0.mpr ⟨_,rfl⟩))
  letI := Fintype.ofFinite τ
  letI := Fintype.ofFinite σ
  have hτ : Fintype.card τ = n := by
    have hh := hb.cardinalMk_eq_trdeg.trans hn
    rw [Cardinal.mk_fintype] at hh
    exact_mod_cast hh
  have hσ : Fintype.card τ + Fintype.card σ = Fintype.card ι := by
    rw [Cardinal.mk_fintype,Cardinal.mk_fintype] at he
    exact_mod_cast he
  obtain ⟨p,hp,h₁⟩ := bound_rank F hb
  obtain ⟨q,hq,h₂⟩ := bound_nullity F hc
  refine ⟨p*q,mul_ne_zero hp hq,fun x hx ↦ ?_⟩
  rw [map_mul,mul_ne_zero_iff] at hx
  have := h₁ x hx.1
  have := h₂ x hx.2
  have := (differential F x).finrank_range_add_finrank_ker
  rw [finrank_pi] at this
  exact hd.trans (congrArg natDim (by omega))

end FiniteHilbert.Tangent
