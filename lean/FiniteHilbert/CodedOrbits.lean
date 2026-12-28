import FiniteHilbert.OrbitLevels

/-!
# Transport of orbit counts to unmarked objects

The objects may live in a higher universe. Only their coefficient
vectors need finite-dimensional coordinates.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {A : Type*} {ι : Type} {k : Subfield ℂ} {c : A → ι → ℂ} {p : A → ℕ}
  {o : A → Set A} {V : Set (Set A)} {T : Set (ι → ℂ)} {r : ℕ}

def codedOrbitsEquiv (hi : Function.Injective c)
    (hp : ∀ x, trSize k (Set.range (c x)) = p x)
    (ho : ∀ x, c '' o x = conjugates k (c x)) (S : Set A) (r : ℕ) :
    ↥(o '' {x ∈ S | p x = r}) ≃ pointOrbits k (c '' S) r := by
  refine (Equiv.Set.imageOfInjOn _ _ (Set.image_injective.mpr hi).injOn).trans
    (Equiv.setCongr ?_)
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨x,⟨hx,hr⟩,rfl⟩,rfl⟩
    exact ⟨c x,⟨⟨x,hx,rfl⟩,(hp x).trans hr⟩,(ho x).symm⟩
  rintro _ ⟨_,⟨⟨x,hx,rfl⟩,hr⟩,rfl⟩
  exact ⟨_,⟨x,⟨hx,(hp x).symm.trans hr⟩,rfl⟩,ho x⟩

theorem finite_by_code (e : V ≃ pointOrbits k T r) :
    V.Finite ↔ (pointOrbits k T r).Finite := by
  rw [← Set.finite_coe_iff,← Set.finite_coe_iff]
  exact e.finite_iff

theorem nonempty_by_code (e : V ≃ pointOrbits k T r) :
    V.Nonempty ↔ (pointOrbits k T r).Nonempty := by
  rw [← Set.nonempty_coe_sort,← Set.nonempty_coe_sort]
  exact e.nonempty_congr

theorem cardinal_by_code [Fintype ι] (e : V ≃ pointOrbits k T r)
    (ha : Stable k ∅ T) (hs : ConstructibleSet T) (hd : natDim (r+1) ≤ affineDim T)
    (hav : Available k r) : Nonempty (V ≃ k) := by
  obtain ⟨g⟩ := Cardinal.eq.mp (ha.orbits_card hs hd hav)
  exact ⟨e.trans g⟩

end FiniteHilbert.Parameters
