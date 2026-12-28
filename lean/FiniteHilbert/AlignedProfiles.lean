import FiniteHilbert.StableSupport

/-! A weak comparison of local profiles along a bijection of supports. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}

theorem aligned_profiles (hx : Represents L x) (hy : Represents M y) (h : y ≤ x)
    (hc : (rootsOf L).card = (rootsOf M).card) :
    ∃ f, Set.InjOn f (rootsOf L) ∧ (rootsOf L).image f = rootsOf M ∧
      (∀ a ∈ rootsOf L, profile L a ≤ profile M (f a)) ∧
      ((∀ a ∈ rootsOf L, profile L a = profile M (f a)) → x = y) := by
  obtain ⟨R,hr,he⟩ := ranked_exists hx.properties.1.1
  obtain ⟨f,hf,hs,hz,hd⟩ := hr.aligned he hx hy h hc
  have he' : rootsOf L = rootsOf R.flatten := by
    ext a
    simp only [rootsOf,List.mem_toFinset,(he.map Prod.fst).mem_iff]
  have hi : Set.InjOn f (rootsOf R.flatten) := he' ▸ hf
  have hp : (joined R f).Perm (relabel L f) := (hr.joined_perm hi).trans (he.symm.map _)
  have hE (a) (ha : a ∈ rootsOf L) : profile (joined R f) (f a) = profile L a := by
    funext j
    exact (hp.map _).sum_eq.trans (relabel_profile hf ha j)
  refine ⟨f,hf,hs,fun a ha ↦ ?_,fun heq ↦ ?_⟩
  · rw [← hE a ha]
    exact hd (f a)
  refine (perm_rep hz ?_).unique hy
  apply (profile_iff hz.properties.1.1 hy.properties.1.1).mpr
  intro t j
  by_cases ht : t ∈ rootsOf M
  · rw [← hs] at ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    exact congrFun ((hE a ha).trans (heq a ha)) j
  have hn : t ∉ rootsOf (joined R f) := by rwa [hr.merge_support,← he',hs]
  rw [profile_off hn,profile_off ht]

end FiniteHilbert.Segre.Collision
