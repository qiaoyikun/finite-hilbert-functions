import FiniteHilbert.QuadraticDerivations

/-! The tangent space to a line of quadratic relations. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.SymSq
open OrbitParam

variable {n q : ℕ}

def velocity (z : Space n) : Endom n →ₗ[ℂ] Space n where
  toFun T := action T z
  map_add' _ _ := by rw [action_add]; rfl
  map_smul' _ _ := by rw [action_smul]; rfl

theorem velocity_apply (z : Space n) (T : Endom n) : velocity z T = action T z := rfl

theorem self_mem_velocity (z : Space n) : z ∈ LinearMap.range (velocity z) := by
  refine ⟨(2 : ℂ)⁻¹ • LinearMap.id,?_⟩
  rw [map_smul,velocity_apply,action_id,← two_smul ℂ,inv_smul_smul₀ two_ne_zero]

theorem line_stabilizer (z : Space n) :
    stabilizer (ℂ ∙ z) = (ℂ ∙ z).comap (velocity z) := by
  ext T
  rw [mem_stabilizer,Submodule.mem_comap,velocity_apply]
  refine ⟨fun h ↦ h _ (Submodule.mem_span_singleton_self z),fun h w hw ↦ ?_⟩
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [map_smul]
  exact Submodule.smul_mem _ _ h

theorem comap_dim {U V : Type} [AddCommGroup U] [AddCommGroup V] [Module ℂ U]
    [Module ℂ V] [FiniteDimensional ℂ U] {L : U →ₗ[ℂ] V} {K : Submodule ℂ V}
    (h : K ≤ LinearMap.range L) :
    finrank ℂ (K.comap L) = finrank ℂ K + finrank ℂ (LinearMap.ker L) := by
  have hd := (L.domRestrict (K.comap L)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,Submodule.map_comap_eq_of_le h,
    LinearMap.ker_domRestrict] at hd
  have he : LinearMap.ker L ≤ K.comap L := LinearMap.ker_le_comap L
  exact hd.symm.trans (congrArg (finrank ℂ K + ·)
    (Submodule.submoduleOfEquivOfLe he).finrank_eq)

theorem line_dim {A : Projection n q} (ha : Function.Surjective A)
    {z : Space n} (hz : z ≠ 0) (hk : LinearMap.ker A = ℂ ∙ z)
    {a : Classes [1,n,q]} (h : law A ∈ orbit a) :
    Presentation.fiberDimension a + 1 = finrank ℂ (LinearMap.range (velocity z)) := by
  have hs := presentation_dim ha h
  have hd := (velocity z).finrank_range_add_finrank_ker
  have hm := (Submodule.span_singleton_le_iff_mem z _).mpr (self_mem_velocity z)
  rw [hk,line_stabilizer,comap_dim hm,finrank_span_singleton hz,← add_assoc] at hs
  rw [finrank_linearMap,finrank_pi,Fintype.card_fin,← sq] at hd
  exact Nat.add_right_cancel (hs.trans hd.symm)

end FiniteHilbert.SymSq
