import FiniteHilbert.TenRelations
import FiniteHilbert.TenCorrection

/-!
# Upper bound at the first ordinary vertex of F10

The two differentials of xz and yz must be counted in stages. Once
δ(xz) vanishes, x² annihilates δz, hence δ(yz) lies in the last plane.
-/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Ten
open Variation

variable {n p q r : ℕ} (B : FrameAt n)

theorem second_rank : finrank ℂ (Cut B 2) = 2*(n+2) := rank _ 0 B
theorem last_rank : finrank ℂ (Cut B (n+3)) = 2 := by
  rw [rank (n+3) (n+1) B]
  omega

theorem rate_mem {i : ℕ} (h : i < p+q+r) (u : Input n) :
    rate B p q r u ∈ Cut B (i+1) := by
  rw [← powers B full (by omega) full_p]
  exact ((words B full full_p).filtration u (m := ![p,q,r]) (by rw [degree_three]; omega)).2

theorem binary_bound :
    finrank ℂ (range (binary_eq B)) ≤ 2*(n+2) := by
  apply le_trans _ (second_rank B).le
  apply rank_bound
  intro u
  rw [binary_eq,sub_apply]
  exact Submodule.sub_mem _ (rate_mem B (by decide) _) (rate_mem B (by decide) _)

theorem square_bound : finrank ℂ (range (square_eq B)) ≤ 2 := by
  apply le_trans _ (last_rank B).le
  apply rank_bound
  intro u
  rw [square_eq,sub_apply]
  refine Submodule.sub_mem _ ?_ (rate_mem B (i := n+2) (by omega) u)
  rw [rate,vary_coords _ _ _ (by decide)]
  norm_num [(letters B full full_p).2.2]
  exact zz_lead B full (by omega) _

theorem side_kernel {u : Input n} (h : u ∈ ker (rate B 1 0 1)) : u 2 ∈ J B := by
  rw [← J_ker B full (by omega) full_p,mem_ker,
    ← pp B full (by decide : 0 < 1) (by decide : 0 < 1),assoc B full (by omega) full_p]
  rw [mem_ker,rate,vary_coords _ _ _ (by decide)] at h
  norm_num [(letters B full full_p).1,(letters B full full_p).2.2] at h
  rw [eq_neg_of_add_eq_zero_right h,map_neg,← assoc B full (by omega) full_p,pz,
    map_zero,LinearMap.zero_apply,neg_zero]

theorem side_image :
    (ker (rate B 1 0 1)).map (rate B 0 1 1) ≤ Cut B (n+3) := by
  rintro _ ⟨u,hu,rfl⟩
  rw [rate,vary_coords _ _ _ (by decide)]
  norm_num [(letters B full full_p).2.1,(letters B full full_p).2.2]
  exact Submodule.add_mem _ (zz_lead B full (by omega) _) (J_mul (by omega) full_p
    (side_kernel B hu) _)

theorem side_bound : finrank ℂ (range (side_eq B)) ≤ 2*(n+2)+2 := by
  rw [side_eq,rank_prod]
  apply Nat.add_le_add _ ((Submodule.finrank_mono (side_image B)).trans (last_rank B).le)
  exact (rank_bound _ (Cut B 2) fun u ↦ rate_mem B (by decide) u).trans (second_rank B).le

theorem full_bound : finrank ℂ (range (fullChart B).test) ≤ 4*(n+3) := by
  apply ((fullChart B).upper (system B) (full_test B)).trans
  apply (rank_prod_le _ _).trans
  apply le_trans (Nat.add_le_add (side_bound B) ((rank_prod_le _ _).trans
    (Nat.add_le_add (binary_bound B) (square_bound B))))
  omega

end FiniteHilbert.Ten
