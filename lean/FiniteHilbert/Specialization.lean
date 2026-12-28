import FiniteHilbert.Orbit
import FiniteHilbert.AffineCardinal
import HilbertModality.LawLocus

/-!
# Tools for proving and ruling out specializations

A polynomial curve certifies a specialization. Ranks of polynomial families
of vectors can only drop. In particular the dimension of the annihilator can
only increase and the dimensions of the powers can only decrease.
-/

noncomputable section
open HilbertModality MvPolynomial Module Filter
namespace FiniteHilbert

variable {d : ℕ} {b c : Law d}

def PolynomialCurve (f : ℂ → Law d) : Prop :=
  ∀ i, ∃ p : Polynomial ℂ, ∀ t, lawCoordinates (f t) i = p.eval t

theorem closure_of_curve {S : Set (Law d)} {f : ℂ → Law d}
    (hp : PolynomialCurve f) (hs : ∀ᶠ t in cofinite, f t ∈ S) (a : ℂ) :
    f a ∈ lawClosure S := by
  apply mem_lawClosure.mpr
  intro p h
  obtain ⟨q, hq⟩ := eval_curve (fun t ↦ lawCoordinates (f t)) hp p
  have he : q = 0 := by
    by_contra hn
    have hh : ∀ᶠ t in cofinite, ¬q.IsRoot t := by
      rw [eventually_cofinite]
      simpa using Polynomial.finite_setOf_isRoot hn
    obtain ⟨t, ht, hne⟩ := (hs.and hh).exists
    exact hne ((hq t).symm.trans (mem_equations.mp h _ ht))
  exact (hq a).trans (by rw [he, Polynomial.eval_zero])

theorem degenerates_of_curve {f : ℂ → Law d}
    (hp : PolynomialCurve f) (hs : ∀ t, t ≠ 0 → f t ∈ lawOrbit b) (h : f 0 = c) :
    Degenerates b c := by
  subst c
  apply closure_of_curve hp _ 0
  rw [eventually_cofinite]
  exact (Set.finite_singleton (0 : ℂ)).subset fun t ht ↦
    Set.mem_singleton_iff.mpr (by_contra fun h ↦ ht (hs t h))

theorem Degenerates.preserve {S : Set (LawIndex d → ℂ)} (h : Degenerates b c)
    (hs : AlgebraicSet S) (hb : ∀ a ∈ lawOrbit b, lawCoordinates a ∈ S) :
    lawCoordinates c ∈ S := by
  apply (show zeroLocus (vanishingIdeal S) ⊆ S from hs.ge)
  refine mem_zeroLocus_iff.mpr fun p hp ↦ mem_lawClosure.mp h p ?_
  exact mem_equations.mpr fun a ha ↦ mem_vanishingIdeal_iff.mp hp _ (hb a ha)

theorem Degenerates.rank_bound {α : Type} {e : ℕ} (h : Degenerates b c)
    (u : Law d → α → Vec e) (hu : ∀ a i, PolyOn lawCoordinates (fun z ↦ u z a i))
    (r : ℕ) (hr : ∀ a ∈ lawOrbit b, finrank ℂ (Submodule.span ℂ (Set.range (u a))) ≤ r) :
    finrank ℂ (Submodule.span ℂ (Set.range (u c))) ≤ r := by
  let v := fun z : LawIndex d → ℂ ↦ u (lawOfCoordinates z)
  have hv (a i) : PolyOn id (fun z ↦ v z a i) := by
    obtain ⟨p, hp⟩ := hu a i
    refine ⟨p, fun z ↦ ?_⟩
    simpa only [lawCoordinates_lawOfCoordinates] using hp (lawOfCoordinates z)
  have ht := LawSpace.algebraic_rank_lt (u := v) hv (r + 1)
  have he (a : Law d) : v (lawCoordinates a) = u a := congrArg u
    (lawOfCoordinates_lawCoordinates a)
  have hh := h.preserve ht (fun a ha ↦ by
    rw [Set.mem_setOf_eq, he]
    exact Nat.lt_succ_of_le (hr a ha))
  rw [Set.mem_setOf_eq, he] at hh
  exact Nat.le_of_lt_succ hh

/-- The left annihilator of a radical multiplication is its kernel as a linear map. -/
def annDim (b : Law d) := finrank ℂ (LinearMap.ker b)

theorem annDim_orbit (h : c ∈ lawOrbit b) : annDim c = annDim b := by
  obtain ⟨g, hg⟩ := h
  have hker : LinearMap.ker c = (LinearMap.ker b).map g.toLinearMap := by
    ext x
    obtain ⟨x, rfl⟩ := g.surjective x
    constructor
    · intro h
      refine ⟨x, LinearMap.mem_ker.mpr (LinearMap.ext fun y ↦ g.injective ?_), rfl⟩
      rw [hg, LinearMap.mem_ker.mp h, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    · rintro ⟨y, hy, he⟩
      change g y = g x at he
      obtain rfl := g.injective he
      apply LinearMap.mem_ker.mpr
      refine LinearMap.ext fun z ↦ ?_
      obtain ⟨z, rfl⟩ := g.surjective z
      rw [← hg, LinearMap.mem_ker.mp hy, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  rw [annDim, annDim, hker]
  exact g.finrank_map_eq _

/-- A linear functional of a law is polynomial in its structure constants. -/
theorem law_linear (l : Law d →ₗ[ℂ] ℂ) : PolyOn lawCoordinates l := by
  classical
  let φ : Law d →ₗ[ℂ] (LawIndex d → ℂ) :=
    ⟨⟨lawCoordinates, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let e := LinearEquiv.ofBijective φ
    ⟨lawCoordinates_injective, fun z ↦ ⟨lawOfCoordinates z, lawCoordinates_lawOfCoordinates z⟩⟩
  let B := Pi.basisFun ℂ (LawIndex d)
  have h := PolyOn.sum (x := lawCoordinates (d := d))
    (f := fun b i ↦ lawCoordinates b i * l (e.symm (B i))) (fun i ↦
      (PolyOn.coord _ i).mul (PolyOn.const _ _))
  apply h.congr
  intro b
  have he := congrArg (fun v ↦ l (e.symm v)) (B.sum_repr (e b))
  simpa only [map_sum, map_smul, smul_eq_mul, LinearEquiv.symm_apply_apply,
    B, Pi.basisFun_repr] using he

theorem Degenerates.annDim_le (h : Degenerates b c) : annDim b ≤ annDim c := by
  let e := (finBasis ℂ (Vec d →ₗ[ℂ] Vec d)).equivFun
  let u := fun b : Law d ↦ fun v ↦ e (b v)
  have hu (v i) : PolyOn lawCoordinates (fun z ↦ u z v i) := by
    exact law_linear
      ⟨⟨fun z ↦ e (z v) i, fun a b ↦ by simp⟩, fun a b ↦ by simp⟩
  have he (a : Law d) :
      finrank ℂ (Submodule.span ℂ (Set.range (u a))) = finrank ℂ (LinearMap.range a) := by
    change finrank ℂ (Submodule.span ℂ (Set.range (e.toLinearMap.comp a))) = _
    rw [← LinearMap.range_coe, Submodule.span_eq, LinearMap.range_comp]
    exact e.finrank_map_eq _
  have hr := h.rank_bound u hu (finrank ℂ (LinearMap.range b)) fun a ha ↦ by
    rw [he]
    have h1 := a.finrank_range_add_finrank_ker
    have h2 := b.finrank_range_add_finrank_ker
    have h3 := annDim_orbit ha
    unfold annDim at h3
    omega
  rw [he] at hr
  unfold annDim
  have h1 := b.finrank_range_add_finrank_ker
  have h2 := c.finrank_range_add_finrank_ker
  omega

theorem Degenerates.power_le (h : Degenerates b c) (t : ℕ) :
    finrank ℂ (powerFromOne c t) ≤ finrank ℂ (powerFromOne b t) := by
  rw [LawSpace.power_eq_span]
  apply h.rank_bound (fun a ↦ LawSpace.product a t)
    (LawSpace.poly_product (β := id) (PolyOn.coord _) t)
  intro a ha
  rw [← LawSpace.power_eq_span]
  obtain ⟨g, hg⟩ := ha
  have he (t) : powerFromOne a t = (powerFromOne b t).map g.toLinearMap := by
    induction t with
    | zero =>
      rw [powerFromOne, powerFromOne, Submodule.map_top]
      exact (LinearMap.range_eq_top.mpr (show Function.Surjective g.toLinearMap from
        g.surjective)).symm
    | succ t ih =>
      rw [powerFromOne, powerFromOne, ih, Submodule.map_span]
      congr 1
      ext z
      constructor
      · rintro ⟨u, _, ⟨y, hy, rfl⟩, rfl⟩
        obtain ⟨u, rfl⟩ := g.surjective u
        exact ⟨_, ⟨u, y, hy, rfl⟩, hg u y⟩
      · rintro ⟨_, ⟨u, y, hy, rfl⟩, rfl⟩
        exact ⟨_, _, ⟨y, hy, rfl⟩, hg u y⟩
  rw [he]
  exact (g.finrank_map_eq _).le

/-- No intermediate law between two laws with the same Hilbert function can
have a different Hilbert function. The intermediate multiplication is arbitrary. -/
theorem intermediate_in_locus {H : HF} {a b c : Law (radicalDim H)}
    (ha : a ∈ X H) (hc : c ∈ X H) (hab : Degenerates a b) (hbc : Degenerates b c) :
    b ∈ X H := by
  have hr (t) (ht : t ≤ lastDegree H) :
      finrank ℂ (powerFromOne b t) = (H.drop (t+1)).sum :=
    le_antisymm ((hab.power_le t).trans_eq (ha.2.2.2.2 t ht))
      ((hc.2.2.2.2 t ht).ge.trans (hbc.power_le t))
  refine ⟨ha.1, ?_, ?_, ?_, hr⟩
  · have h := hab.preserve (LawSpace.algebraic_comm _) fun z hz ↦ by
      rw [Set.mem_setOf_eq, lawOfCoordinates_lawCoordinates]
      exact (lawOrbit_subset_X ha hz).2.1
    rwa [Set.mem_setOf_eq, lawOfCoordinates_lawCoordinates] at h
  · have h := hab.preserve (LawSpace.algebraic_assoc _) fun z hz ↦ by
      rw [Set.mem_setOf_eq, lawOfCoordinates_lawCoordinates]
      exact (lawOrbit_subset_X ha hz).2.2.1
    rwa [Set.mem_setOf_eq, lawOfCoordinates_lawCoordinates] at h
  · rw [← Submodule.finrank_eq_zero, hr _ le_rfl, ← ha.2.2.2.2 _ le_rfl, ha.2.2.2.1]
    simp

end FiniteHilbert
