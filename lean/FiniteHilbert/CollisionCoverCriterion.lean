import FiniteHilbert.IntermediateCollision

/-! A cover changing support is exactly one pure merge with the specified loss of labels. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}

theorem Ranked.drop_iff (hr : Ranked rows) (hs : Ranked other)
    (hx : Represents rows.flatten x) (hy : Represents other.flatten y)
    (hc : (rootsOf other.flatten).card < (rootsOf rows.flatten).card) :
    y ⋖ x ↔ y ≤ x ∧ RootStep (rootsOf rows.flatten).card (rootsOf other.flatten).card ∧
      tails rows = tails other :=
  ⟨fun h ↦ ⟨h.1.le,hr.root_step hs hx hy h hc,hr.covBy_tails hs hx hy h hc⟩,
   fun h ↦ hr.collision_cover hs hx hy h.1 h.2.1 h.2.2⟩

theorem Ranked.pure_iff (hr : Ranked rows) (hs : Ranked other)
    (hx : Represents rows.flatten x) (hy : Represents other.flatten y)
    (hc : (rootsOf other.flatten).card < (rootsOf rows.flatten).card) :
    y ⋖ x ↔ RootStep (rootsOf rows.flatten).card (rootsOf other.flatten).card ∧
      ∃ f, Allowed rows.flatten f ∧ (joined rows f).Perm other.flatten := by
  rw [hr.drop_iff hs hx hy hc]
  constructor
  · rintro ⟨h,hs',ht⟩
    obtain ⟨f,hf,hd⟩ := (hr.regular_iff (List.Perm.refl _) hx hy).mp h
    exact ⟨hs',f,hf,hr.pure hs hd ht⟩
  rintro ⟨hc',f,hf,hp⟩
  refine ⟨(hr.regular_iff (List.Perm.refl _) hx hy).mpr
    ⟨f,hf,fun _ _ ↦ le_of_eq (hp.map _).sum_eq⟩,hc',?_⟩
  rw [← hr.merge_tails f]
  exact le_antisymm ((hr.merge f).tails_le hs (fun _ _ ↦ le_of_eq (hp.map _).sum_eq))
    (hs.tails_le (hr.merge f) (fun _ _ ↦ le_of_eq (hp.symm.map _).sum_eq))

end FiniteHilbert.Segre.Collision
