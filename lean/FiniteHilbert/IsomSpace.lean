import FiniteHilbert.IsomMatrix
import HilbertModality.OrbitRelation
import HilbertModality.FiberCells

/-!
# Isomorphism spaces are locally closed

Fix the source product. The graph with varying target and the
individual spaces are defined by multiplication equations and one
nonvanishing determinant. A change of target acts linearly.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.LawIsom

variable {d : ℕ} {b c a : Law d} {x : Entries d}

def homs (b c : Law d) : Set (Entries d) :=
  {x | ∀ u v, lin x (b u v) = c (lin x u) (lin x v)}

def space (b c : Law d) := gl d ∩ homs b c

def stabilizer (b : Law d) := space b b

theorem nonempty_iff : (space b c).Nonempty ↔ c ∈ lawOrbit b := by
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨equiv hx,h⟩
  rintro ⟨q,hq⟩
  refine ⟨_,coords_gl q,?_⟩
  change ∀ u v, lin _ (b u v) = c (lin _ u) (lin _ v)
  rw [lin_coords]
  exact hq

theorem stabilizer_nonempty (b : Law d) : (stabilizer b).Nonempty :=
  nonempty_iff.mpr (lawOrbit_refl b)

theorem homs_equations {ι : Type} (b : Law d)
    {X : (ι → ℂ) → Entries d} {C : (ι → ℂ) → Law d}
    (hx : ∀ i, PolyOn id (fun z ↦ X z i))
    (hc : ∀ i, PolyOn id (fun z ↦ lawCoordinates (C z) i)) :
    AlgebraicSet {z | X z ∈ homs b (C z)} := by
  unfold homs
  refine algebraic_forall fun u ↦ algebraic_forall fun v ↦ ?_
  exact algebraic_vec_eq (f := fun z ↦ lin (X z) (b u v))
    (g := fun z ↦ C z (lin (X z) u) (lin (X z) v))
    (lin_poly hx _) (PolyOn.law_apply (β := C)
      (u := fun z ↦ lin (X z) u) (v := fun z ↦ lin (X z) v)
      hc (lin_poly hx u) (lin_poly hx v))

theorem algebraic_homs (b c : Law d) : AlgebraicSet (homs b c) :=
  homs_equations b (X := id) (C := fun _ ↦ c)
    (PolyOn.coord _) (fun _ ↦ PolyOn.const id _)

theorem constructible_gl (d : ℕ) : ConstructibleSet (gl d) := by
  simpa only [compl_compl] using (algebraic_singular d).constructible.compl

theorem constructible_space (b c : Law d) : ConstructibleSet (space b c) :=
  (constructible_gl d).inter (algebraic_homs b c).constructible

def post (q : Vec d ≃ₗ[ℂ] Vec d) (x : Entries d) :=
  coords (q.toLinearMap.comp (lin x))

@[simp] theorem lin_post (q : Vec d ≃ₗ[ℂ] Vec d) (x : Entries d) :
    lin (post q x) = q.toLinearMap.comp (lin x) := lin_coords _

theorem post_poly (q : Vec d ≃ₗ[ℂ] Vec d) (i : Coeff d) :
    PolyOn id (fun x ↦ post q x i) := by
  simp only [post,coords,LinearMap.toMatrix'_apply,LinearMap.comp_apply]
  exact PolyOn.linear_apply (lin_poly (PolyOn.coord id) _) q.toLinearMap i.1

theorem post_mem (q : Vec d ≃ₗ[ℂ] Vec d)
    (h : ∀ u v, q (c u v) = a (q u) (q v)) (hx : x ∈ space b c) :
    post q x ∈ space b a := by
  obtain ⟨hi,hm⟩ := hx
  constructor
  · change Function.Bijective (lin _)
    rw [lin_post]
    exact q.bijective.comp hi
  intro u v
  simp only [lin_post,LinearMap.comp_apply,LinearEquiv.coe_coe,hm u v,h]

@[simp] theorem post_left (q : Vec d ≃ₗ[ℂ] Vec d) (x : Entries d) :
    post q.symm (post q x) = x := by
  apply lin_injective
  ext u i
  simp

theorem image_space (b : Law d) (q : Vec d ≃ₗ[ℂ] Vec d)
    (h : ∀ u v, q (c u v) = a (q u) (q v)) :
    post q '' space b c = space b a := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr (fun _ hx ↦ post_mem q h hx)) ?_
  intro x hx
  have hh (u v) : q.symm (a u v) = c (q.symm u) (q.symm v) := by
    apply q.injective
    rw [h,q.apply_symm_apply,q.apply_symm_apply,q.apply_symm_apply]
  exact ⟨post q.symm x,post_mem _ hh hx,post_left q.symm x⟩

theorem space_dim_le (b : Law d) (h : a ∈ lawOrbit c) :
    affineDim (space b a) ≤ affineDim (space b c) := by
  obtain ⟨q,hq⟩ := h
  rw [← image_space b q hq]
  exact affineDim_polynomial_image _ (post_poly q)

theorem space_dim (h : c ∈ lawOrbit b) :
    affineDim (space b c) = affineDim (stabilizer b) :=
  le_antisymm (space_dim_le b h) (space_dim_le b (lawOrbit_symm h))

end FiniteHilbert.LawIsom
