import FiniteHilbert.DerivationDimension

/-!
# The infinitesimal rank conditions are algebraic on all bilinear laws
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert

variable {d : ℕ}

theorem rank_condition {U V : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Law d → U →ₗ[ℂ] V)
    (hp : ∀ u (L : Dual ℂ V), PolyOn lawCoordinates (fun b ↦ L (f b u))) (m : ℕ) :
    AlgebraicSet {z | finrank ℂ (LinearMap.range (f (lawOfCoordinates z))) < m} := by
  let e := (finBasis ℂ V).equivFun
  let g (z : LawIndex d → ℂ) := e.toLinearMap.comp (f (lawOfCoordinates z))
  have hg (u i) : PolyOn id (fun z ↦ g z u i) := by
    obtain ⟨p,he⟩ := hp u ((LinearMap.proj i).comp e.toLinearMap)
    refine ⟨p,fun z ↦ ?_⟩
    simpa only [lawCoordinates_lawOfCoordinates] using he (lawOfCoordinates z)
  have ht := HilbertModality.LawSpace.algebraic_rank_lt (u := fun z u ↦ g z u) hg m
  have he (z) : finrank ℂ (Submodule.span ℂ (Set.range fun u ↦ g z u)) =
      finrank ℂ (LinearMap.range (f (lawOfCoordinates z))) := by
    have hr : (Set.range fun u ↦ g z u) = (LinearMap.range (g z) : Set _) := by
      ext w
      exact (LinearMap.mem_range).symm
    rw [hr,Submodule.span_eq]
    dsimp only [g]
    rw [LinearMap.range_comp,e.finrank_map_eq]
  simp only [he] at ht
  exact ht

def leibnizAt (T : OrbitParam.Endom d) : Law d →ₗ[ℂ] Law d where
  toFun b := leibniz b T
  map_add' a b := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    simp only [leibniz_apply,LinearMap.add_apply,map_add]
    abel
  map_smul' c a := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    simp only [leibniz_apply,LinearMap.smul_apply,map_smul,smul_sub,RingHom.id_apply]

theorem algebraic_orbit_rank (d m : ℕ) :
    AlgebraicSet {z : LawIndex d → ℂ |
      finrank ℂ (LinearMap.range (leibniz (lawOfCoordinates z))) < m} := by
  apply rank_condition (d := d) (U := OrbitParam.Endom d) (V := Law d) leibniz
  intro T L
  exact (law_linear (d := d) (L.comp (leibnizAt T))).congr fun _ ↦ rfl

end FiniteHilbert
