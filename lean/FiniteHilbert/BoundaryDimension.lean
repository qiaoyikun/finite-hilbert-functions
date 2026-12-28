import FiniteHilbert.OrbitBoundary
import HilbertModality.Components

/-! A proper closed part of an irreducible set has smaller dimension. -/

noncomputable section
open HilbertModality
namespace FiniteHilbert

variable {d : ℕ} {S T : Set (Law d)}

theorem lawDim_closure (S : Set (Law d)) : lawDim (lawClosure S) = lawDim S :=
  congrArg (fun I : Ideal (LawPoly d) ↦ ringKrullDim (LawPoly d ⧸ I))
    (equations_closure S)

theorem lawDim_lt_of_prime (hp : (equations T).IsPrime) (h : S ⊆ lawClosure T)
    (hn : ¬ T ⊆ lawClosure S) : lawDim S < lawDim T := by
  obtain ⟨t,ht,_⟩ := Set.not_subset.mp hn
  rcases S.eq_empty_or_nonempty with rfl|hs
  · obtain ⟨j,hj⟩ := lawDim_eq_nat (show T.Nonempty from ⟨t,ht⟩)
    rw [hj,lawDim,Set.image_empty,affineDim_empty]
    exact WithBot.bot_lt_coe _
  by_contra! he
  obtain ⟨j,hj⟩ := lawDim_eq_nat hs
  have hm : ¬natDim (j+1) ≤ lawDim (lawClosure T) := by
    rw [lawDim_closure]
    intro hu
    have := natDim_le_natDim.mp ((hu.trans he).trans_eq hj)
    omega
  obtain ⟨p,hp',hq⟩ := common_minimalPrime_of_full_dimension
    (Set.image_mono (f := lawCoordinates) h) hj hm
  change p ∈ (equations (lawClosure T)).minimalPrimes at hq
  rw [equations_closure] at hq
  apply hn
  exact subset_lawClosure_iff.mpr (hp'.1.2.trans (hq.2 ⟨hp,le_rfl⟩ hq.1.2))

/-- The dimension bound holds for the entire boundary, even for an
infinite union of proper degenerations. -/
theorem boundary_dim_lt (a : Law d) :
    lawDim (orbitBoundary a) < lawDim (lawOrbit a) := by
  refine lawDim_lt_of_prime (orbit_prime _) Set.diff_subset ?_
  rw [boundary_closed]
  exact fun h ↦ (h (lawOrbit_refl a)).2 (lawOrbit_refl a)

end FiniteHilbert
