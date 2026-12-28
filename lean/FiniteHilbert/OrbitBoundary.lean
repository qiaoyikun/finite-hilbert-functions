import FiniteHilbert.OrbitPrime
import HilbertModality.Chevalley

/-!
# Orbits are open in their closures

All bilinear laws are allowed. A constructible subset with prime
vanishing ideal contains a principal open subset of its closure.
Transporting this patch separates each orbit point from the boundary.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace FiniteHilbert

section
variable {ι : Type} {S T : Set (ι → ℂ)}

private theorem separate (ht : AlgebraicSet T) (h : ¬ S ⊆ T) :
    ∃ p ∈ vanishingIdeal T, p ∉ vanishingIdeal S := by
  by_contra! hn
  rw [show T = _ from ht] at h
  exact h ((zeroLocus_vanishingIdeal_le _).trans (zeroLocus_anti_mono hn))

theorem principal_open_of_constructible (hc : ConstructibleSet S)
    (hp : (vanishingIdeal S).IsPrime) :
    ∃ p ∉ vanishingIdeal S,
      ∀ x ∈ zeroLocus (vanishingIdeal S), eval x p ≠ 0 → x ∈ S := by
  obtain ⟨k,C,D,h,hmem⟩ := hc
  have he : ∃ i, S ⊆ C i ∧ ¬ S ⊆ D i := by
    by_contra! hh
    have hs (i : Fin k) : ∃ p ∉ vanishingIdeal S,
        ∀ x ∈ S, x ∈ C i → x ∉ D i → eval x p = 0 := by
      by_cases hi : S ⊆ C i
      · exact ⟨1,(Ideal.ne_top_iff_one _).mp hp.ne_top,fun _ hx _ hn ↦ (hn (hh i hi hx)).elim⟩
      obtain ⟨p,hp,hq⟩ := separate (h i).1 hi
      exact ⟨p,hq,fun x _ hx _ ↦ mem_vanishingIdeal_iff.mp hp x hx⟩
    choose p hn hz using hs
    have ha : (∏ i, p i) ∈ vanishingIdeal S := by
      apply mem_vanishingIdeal_iff.mpr
      intro x hx
      obtain ⟨i,hi,hu⟩ := (hmem x).mp hx
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hz i x hx hi hu)
    obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp ha
    exact hn i hi
  obtain ⟨i,hi,hn⟩ := he
  obtain ⟨p,hp,hn⟩ := separate (h i).2 hn
  refine ⟨p,hn,fun x hx hx' ↦ (hmem x).mpr ⟨i,?_,fun hh ↦ hx'
    (mem_vanishingIdeal_iff.mp hp x hh)⟩⟩
  rw [show C i = _ from (h i).1]
  exact zeroLocus_anti_mono (vanishingIdeal_anti_mono hi) hx

end

variable {d : ℕ} {a b : Law d}

theorem orbit_constructible (a : Law d) : ConstructibleSet (lawCoordinates '' lawOrbit a) := by
  obtain ⟨ι,_,D,f,hd,hf⟩ := orbit_polynomial a
  rw [hf]
  exact hd.constructible.image fun i ↦ ⟨f i,fun _ ↦ rfl⟩

/-- The boundary is absolute in the ambient affine space of bilinear laws. -/
def orbitBoundary (a : Law d) : Set (Law d) := lawClosure (lawOrbit a) \ lawOrbit a

theorem boundary_invariant (hb : b ∈ orbitBoundary a) :
    lawOrbit b ⊆ orbitBoundary a :=
  fun _ h ↦ ⟨orbit_closure_invariant hb.1 h,fun hh ↦ hb.2 (lawOrbit_trans hh (lawOrbit_symm h))⟩

theorem orbit_patch (hb : b ∈ lawOrbit a) :
    ∃ p ∈ equations (orbitBoundary a), eval (lawCoordinates b) p ≠ 0 := by
  obtain ⟨p,hp,h⟩ := principal_open_of_constructible (orbit_constructible a) (orbit_prime a)
  change p ∉ equations (lawOrbit a) at hp
  rw [mem_equations] at hp
  push_neg at hp
  obtain ⟨c,hc,hp⟩ := hp
  obtain ⟨g,hg⟩ := lawOrbit_trans (lawOrbit_symm hb) hc
  have he : transport g b = c := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    rw [transport_apply,hg,g.apply_symm_apply,g.apply_symm_apply]
  obtain ⟨q,hq⟩ := PolyOn.eval (y := fun z ↦ lawCoordinates (transport g z)) (transport_poly g) p
  refine ⟨q,mem_equations.mpr ?_,by simpa only [← hq,he] using hp⟩
  intro z hz
  have hu := boundary_invariant hz (transport_mem g z)
  rw [← hq]
  by_contra hn
  obtain ⟨y,hy,hy'⟩ := h _ hu.1 hn
  exact hu.2 (lawCoordinates_injective hy' ▸ hy)

theorem boundary_closed (a : Law d) : lawClosure (orbitBoundary a) = orbitBoundary a := by
  refine Set.Subset.antisymm ?_ (subset_lawClosure _)
  intro b hb
  have hsub : orbitBoundary a ⊆ lawClosure (lawOrbit a) := Set.diff_subset
  have he := subset_lawClosure_iff.mp hsub
  refine ⟨mem_lawClosure.mpr fun p hp ↦ mem_lawClosure.mp hb p (he hp),?_⟩
  intro h
  obtain ⟨p,hp,hn⟩ := orbit_patch h
  exact hn (mem_lawClosure.mp hb p hp)

end FiniteHilbert
