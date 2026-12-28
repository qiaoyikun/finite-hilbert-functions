import FiniteHilbert.SymmetricSquare
import HilbertModality.QuadraticLaws
import HilbertModality.OneOutput
import HilbertModality.LawComparison

/-!
# Laws with cube-zero radical

The change-of-basis problem reduces to the action of the symmetric square on
the kernel of the multiplication map. Changes of generators by elements of
the radical square are allowed throughout.
-/

noncomputable section
open HilbertModality HilbertModality.Quad Module
namespace FiniteHilbert.SymSq

abbrev Projection (n q : ℕ) := Space n →ₗ[ℂ] Vec q
variable {n q : ℕ} {A B : Projection n q}

def entries (A : Projection n q) : Index n q → ℂ := fun x ↦ A (basis n x.1) x.2

/-- Linear maps out of the symmetric square are determined by their values on squares. -/
theorem squares_ext {M : Type} [AddCommGroup M] [Module ℂ M]
    {A B : Space n →ₗ[ℂ] M} (he : ∀ x, A (mul n x x) = B (mul n x x)) : A = B := by
  apply hom_ext
  intro x y
  have h := he (x+y)
  simp only [map_add,LinearMap.add_apply,mul_symm y x,he] at h
  have hd : (2 : ℂ) • A (mul n x y) = (2 : ℂ) • B (mul n x y) := by
    rw [two_smul,two_smul]
    linear_combination (norm := abel) h
  exact (smul_right_injective M (two_ne_zero : (2 : ℂ) ≠ 0)) hd

theorem good (h : Function.Surjective A) : entries A ∈ Quad.good n q := by
  change Submodule.span ℂ (Set.range (A ∘ basis n)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top,
    LinearMap.range_eq_top.mpr h]

def law (A : Projection n q) : Law (n+q) := Quad.law (entries A)

theorem law_apply (A : Projection n q) (x y : Vec (n+q)) :
    law A x y = right n q (A (mul n (front n q x) (front n q y))) := by
  have he : pairing (entries A) = (mul n).compr₂ A := by
    apply product_ext
    intro i j
    rw [pairing_basis, LinearMap.compr₂_apply, mul_basis]
    rfl
  rw [law, Quad.law_apply, he]
  rfl

theorem mem (hn : 0 < n) (hq : 0 < q) (h : Function.Surjective A) :
    law A ∈ X [1,n,q] := Quad.law_mem hn hq (good h)

theorem surj_of_mem (h : law A ∈ X [1,n,q]) : Function.Surjective A := by
  have hh : finrank ℂ (powerFromOne (law A) 1) = q := h.2.2.2.2 1 (by change 1 ≤ 2; decide)
  have hs : powerFromOne (law A) 1 ≤ (LinearMap.range A).map (right n q) := by
    rw [powerFromOne]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, y, _, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, (law_apply A x y).symm⟩
  have hl := (Submodule.finrank_mono hs).trans (Submodule.finrank_map_le _ _)
  rw [hh] at hl
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm (Submodule.finrank_le _) (by simpa [Vec] using hl)

/-- Every product with the given Hilbert function arises this way. -/
theorem exists_projection {b : Law (n+q)} (hb : b ∈ X [1,n,q]) :
    ∃ A : Projection n q, Function.Surjective A ∧ b ∈ lawOrbit (law A) := by
  let F := fun (A : Projection n q) (v : Vec n) ↦ A (mul n v v)
  have h1 : finrank ℂ (powerFromOne b 1) = q := hb.2.2.2.2 1 (by change 1 ≤ 2; decide)
  obtain ⟨A, f, hf⟩ := square_table_of_cube_zero F hb.2.1 hb.2.2.2.1
    (h1.trans (by simp [Vec])) (by simp [Vec, radicalDim]) (by
      intro Q
      let T := QuadraticMap.associatedHom ℂ Q
      have hT : ∀ x y, T x y = T y x := QuadraticMap.associated_isSymm ℂ Q
      refine ⟨lift T hT, LinearEquiv.refl _ _, LinearEquiv.refl _ _, fun v ↦ ?_⟩
      exact (QuadraticMap.associated_eq_self_apply ℂ Q v).symm.trans
        (lift_mul T hT v v).symm)
  have hs : ∀ x y, law A x y = law A y x :=
    fun x y ↦ by rw [law_apply, law_apply, mul_symm]
  let e := (LinearEquiv.prodComm ℂ (Vec q) (Vec n)).trans (Quad.split n q).symm
  have he (v : Vec q × Vec n) : law A (e v) (e v) = e (F A v.2, 0) := by
    rw [law_apply]
    have hu : front n q (e v) = v.2 := by
      change (Quad.split n q ((Quad.split n q).symm (v.2, v.1))).1 = _
      rw [LinearEquiv.apply_symm_apply]
    rw [hu]
    rfl
  have ho := orbit_of_square_table (fun v : Vec q × Vec n ↦ (F A v.2, 0)) hs hb.2.1
    ⟨e, he⟩ ⟨f, hf⟩
  exact ⟨A, surj_of_mem (lawOrbit_subset_X hb (lawOrbit_symm ho)), ho⟩

/-- Two surjections with the same kernel differ by an output isomorphism. -/
theorem change_output (ha : Function.Surjective A) (hb : Function.Surjective B)
    (he : LinearMap.ker A = LinearMap.ker B) :
    ∃ g : Vec q ≃ₗ[ℂ] Vec q, ∀ v, g (A v) = B v := by
  obtain ⟨f, hf⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ha)
  have h (v) : B (f (A v)) = B v := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← LinearMap.mem_ker, ← he, LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hf (A v))
  have hs : Function.Surjective (B.comp f) := by
    intro w
    obtain ⟨v, rfl⟩ := hb w
    exact ⟨A v, h v⟩
  exact ⟨LinearEquiv.ofBijective (B.comp f) ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩, h⟩

theorem orbit_of_ker (ha : Function.Surjective A) (hb : Function.Surjective B)
    (g : Vec n ≃ₗ[ℂ] Vec n) (he : ∀ z, A z = 0 ↔ B (act g z) = 0) :
    law B ∈ lawOrbit (law A) := by
  have hk : LinearMap.ker A = LinearMap.ker (B.comp (act g).toLinearMap) :=
    SetLike.ext fun x ↦ he x
  obtain ⟨f, hf⟩ := change_output (B := B.comp (act g).toLinearMap) ha
    (hb.comp (act g).surjective) hk
  let e := ((Quad.split n q).trans (g.prodCongr f)).trans (Quad.split n q).symm
  have hr (v) : e (right n q v) = right n q (f v) := by
    change (Quad.split n q).symm ((g.prodCongr f)
      (Quad.split n q ((Quad.split n q).symm (0, v)))) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.prodCongr_apply, map_zero]
    rfl
  have hl (v) : front n q (e v) = g (front n q v) := by
    change (Quad.split n q ((Quad.split n q).symm
      ((g.prodCongr f) (Quad.split n q v)))).1 = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨e, fun x y ↦ ?_⟩
  rw [law_apply, law_apply, hr, hf, LinearMap.comp_apply, LinearEquiv.coe_coe, act_mul, hl, hl]

theorem ker_of_orbit (ha : Function.Surjective A) (h : law B ∈ lawOrbit (law A)) :
    ∃ g : Vec n ≃ₗ[ℂ] Vec n, ∀ z, A z = 0 ↔ B (act g z) = 0 := by
  obtain ⟨e, he⟩ := h
  let L := (front n q).comp (e.toLinearMap.comp (left n q))
  have hh : e.toLinearMap.comp ((right n q).comp A) =
      (right n q).comp (B.comp (symMap L)) := by
    apply hom_ext
    intro x y
    have hv := he (left n q x) (left n q y)
    rw [law_apply, front_left, front_left, law_apply] at hv
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, symMap_mul]
    exact hv
  have hr (x) : front n q (e (right n q x)) = 0 := by
    obtain ⟨z, rfl⟩ := ha x
    change front n q ((e.toLinearMap.comp ((right n q).comp A)) z) = _
    rw [hh, LinearMap.comp_apply, front_right]
  have hs : Function.Surjective L := by
    intro u
    obtain ⟨x, hx⟩ := e.surjective (left n q u)
    have ht := congrArg (fun v ↦ front n q (e v)) (decompose n q x)
    simp only [map_add, hr, add_zero, hx, front_left] at ht
    exact ⟨front n q x, ht⟩
  let g := LinearEquiv.ofBijective L ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩
  refine ⟨g, fun z ↦ ?_⟩
  have hz : e (right n q (A z)) = right n q (B (act g z)) := DFunLike.congr_fun hh z
  rw [← map_eq_zero_iff (right n q) (right_injective _ _) (x := A z),
    ← e.map_eq_zero_iff, hz, map_eq_zero_iff _ (right_injective _ _)]

end FiniteHilbert.SymSq
