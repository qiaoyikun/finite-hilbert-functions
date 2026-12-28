import HilbertModality.Finiteness
import HilbertModality.LawCoordinates
import HilbertModality.DenseFiber

/-!
# Orbit closure of radical products

All closures are Zariski closures in the tensor coordinates of the radical.
We use ideals of polynomial identities to avoid any implicit Euclidean topology.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace FiniteHilbert

variable {d : ℕ} {β γ δ : Law d}

abbrev LawPoly (d : ℕ) := MvPolynomial (LawIndex d) ℂ

def equations (S : Set (Law d)) : Ideal (LawPoly d) :=
  vanishingIdeal (lawCoordinates '' S)

theorem mem_equations {p : LawPoly d} {S : Set (Law d)} :
    p ∈ equations S ↔ ∀ β ∈ S, eval (lawCoordinates β) p = 0 := by
  simp only [equations, mem_vanishingIdeal_iff, Set.forall_mem_image]

def lawClosure (S : Set (Law d)) : Set (Law d) :=
  lawCoordinates ⁻¹' zeroLocus (equations S)

theorem mem_lawClosure {S : Set (Law d)} :
    β ∈ lawClosure S ↔ ∀ p ∈ equations S, eval (lawCoordinates β) p = 0 :=
  mem_zeroLocus_iff

theorem subset_lawClosure (S : Set (Law d)) : S ⊆ lawClosure S :=
  fun β hβ ↦ mem_lawClosure.mpr fun _ hp ↦ mem_equations.mp hp β hβ

theorem subset_lawClosure_iff {S T : Set (Law d)} :
    S ⊆ lawClosure T ↔ equations T ≤ equations S :=
  ⟨fun h _ hp ↦ mem_equations.mpr fun _ hb ↦ mem_lawClosure.mp (h hb) _ hp,
    fun h _ hb ↦ mem_lawClosure.mpr fun _ hp ↦ mem_equations.mp (h hp) _ hb⟩

theorem equations_anti : Antitone (equations (d := d)) :=
  fun _ _ h _ hp ↦ mem_equations.mpr fun _ hx ↦ mem_equations.mp hp _ (h hx)

@[simp] theorem equations_closure (S : Set (Law d)) :
    equations (lawClosure S) = equations S :=
  le_antisymm (equations_anti (subset_lawClosure S)) (subset_lawClosure_iff.mp Set.Subset.rfl)

theorem lawClosure_mono : Monotone (lawClosure (d := d)) :=
  fun _ _ h ↦ subset_lawClosure_iff.mpr (by rw [equations_closure]; exact equations_anti h)

/-- A polynomial map of the coordinates sends closure points to closure points. -/
theorem map_closure {e : ℕ} {S : Set (Law d)} {T : Set (Law e)}
    (f : Law d → Law e)
    (hf : ∀ i, PolyOn lawCoordinates (fun b ↦ lawCoordinates (f b) i))
    (h : Set.MapsTo f S T) : Set.MapsTo f (lawClosure S) (lawClosure T) := by
  intro b hb
  refine mem_lawClosure.mpr fun p hp ↦ ?_
  obtain ⟨q, hq⟩ := PolyOn.eval (y := fun b ↦ lawCoordinates (f b)) hf p
  exact (hq b).trans (mem_lawClosure.mp hb q (mem_equations.mpr fun a ha ↦
    (hq a).symm.trans (mem_equations.mp hp _ (h ha))))

/-- Transport of a product along a change of radical coordinates. -/
def transport (g : Vec d ≃ₗ[ℂ] Vec d) (b : Law d) : Law d :=
  (g.arrowCongr (g.arrowCongr g)) b

theorem transport_apply (g : Vec d ≃ₗ[ℂ] Vec d) (b : Law d) (x y : Vec d) :
    transport g b x y = g (b (g.symm x) (g.symm y)) := rfl

theorem transport_mem (g : Vec d ≃ₗ[ℂ] Vec d) (b : Law d) : transport g b ∈ lawOrbit b :=
  ⟨g, fun x y ↦ by rw [transport_apply, g.symm_apply_apply, g.symm_apply_apply]⟩

theorem transport_poly (g : Vec d ≃ₗ[ℂ] Vec d) (i : LawIndex d) :
    PolyOn lawCoordinates (fun b ↦ lawCoordinates (transport g b) i) := by
  obtain ⟨i, j, k⟩ := i
  exact PolyOn.linear_apply (u := fun b : Law d ↦ b (g.symm (basisVector i))
    (g.symm (basisVector j))) (PolyOn.law_apply (β := id)
    (u := fun _ ↦ g.symm (basisVector i)) (v := fun _ ↦ g.symm (basisVector j))
    (PolyOn.coord _) (fun _ ↦ PolyOn.const _ _) (fun _ ↦ PolyOn.const _ _)) g.toLinearMap k

theorem orbit_closure_invariant (h : γ ∈ lawClosure (lawOrbit β)) :
    lawOrbit γ ⊆ lawClosure (lawOrbit β) := by
  rintro δ ⟨g, hg⟩
  have he : transport g γ = δ := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    rw [transport_apply, hg, g.apply_symm_apply, g.apply_symm_apply]
  rw [← he]
  exact map_closure (transport g) (transport_poly g)
    (fun _ hx ↦ lawOrbit_trans hx (transport_mem g _)) h

/-- The first argument is the general law, the second its possible limit. -/
def Degenerates (β γ : Law d) : Prop := γ ∈ lawClosure (lawOrbit β)

theorem degenerates_iff : Degenerates β γ ↔ equations (lawOrbit β) ≤ equations (lawOrbit γ) :=
  ⟨fun h ↦ subset_lawClosure_iff.mp (orbit_closure_invariant h),
    fun h ↦ subset_lawClosure_iff.mpr h (lawOrbit_refl γ)⟩

theorem Degenerates.refl (β : Law d) : Degenerates β β := degenerates_iff.mpr le_rfl

theorem Degenerates.of_orbit (h : γ ∈ lawOrbit β) : Degenerates β γ :=
  subset_lawClosure _ h

theorem Degenerates.trans (h : Degenerates β γ) (k : Degenerates γ δ) : Degenerates β δ :=
  degenerates_iff.mpr ((degenerates_iff.mp h).trans (degenerates_iff.mp k))

/-- Two orbits specializing to one another coincide. The companion's common-component
lemma uses constructibility of polynomial images and applies to all products. -/
theorem Degenerates.antisymm (h : Degenerates β γ) (k : Degenerates γ β) :
    γ ∈ lawOrbit β := by
  have he := le_antisymm (degenerates_iff.mp h) (degenerates_iff.mp k)
  let J := vanishingIdeal ({lawCoordinates β} : Set (LawIndex d → ℂ))
  have hJ : equations (lawOrbit β) ≤ J := by
    intro p hp
    exact mem_vanishingIdeal_iff.mpr (by
      rintro _ rfl
      exact mem_equations.mp hp β (lawOrbit_refl β))
  haveI : J.IsPrime := by unfold J; infer_instance
  obtain ⟨p, hp, _⟩ := Ideal.exists_minimalPrimes_le hJ
  have hq : p ∈ (equations (lawOrbit γ)).minimalPrimes := he ▸ hp
  obtain ⟨_, hb, hc⟩ := lawOrbit_inter_of_common_minimalPrime β γ p hp hq
  exact lawOrbit_trans hb (lawOrbit_symm hc)

end FiniteHilbert
