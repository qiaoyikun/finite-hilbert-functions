import FiniteHilbert.OrderedGalois

/-! A field automorphism followed by a projectivity identifying the
conjugated divisor with the original one. Only values on the support
are needed to permute the ordered lists. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical

variable {d : ℕ} {u v w : Vec d} {i j : Fin d} {σ : ℂ ≃+* ℂ}
variable {s t : Index d → ℂ}
variable {k L : Subfield ℂ} {hd : 2 ≤ d}
open Parameters

structure Change (u : Vec d) (σ : ℂ ≃+* ℂ) where
  A : ℂ
  B : ℂ
  C : ℂ
  D : ℂ
  nonzero : D*A ≠ B*C
  perm : Equiv.Perm (Fin d)
  action : ∀ i, B + σ (u i)*A = u (perm i) * (D + σ (u i)*C)

theorem change_exists {π : Equiv.Perm (Fin d)} (h : u ∘ π ∈ images (σ ∘ u)) :
    ∃ M : Change u σ, M.perm = π := by
  obtain ⟨A,B,C,D,hn,he⟩ := (descent (RingHom.id ℂ) (σ ∘ u) (u ∘ π)).mp h
  exact ⟨⟨A,B,C,D,hn,π,he⟩,rfl⟩

theorem change_of_fixes (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
    (hs : Fixes L ∅ σ) : Nonempty (Change u σ) := by
  obtain ⟨π,hπ⟩ := match_conjugate hL hs
  exact ⟨(change_exists hπ).choose⟩

namespace Change
variable (M : Change u σ)

def det := M.D*M.A - M.B*M.C
def top (x : ℂ) := M.B + σ x*M.A
def bot (x : ℂ) := M.D + σ x*M.C
def move (x : ℂ) := M.top x / M.bot x

theorem det_ne : M.det ≠ 0 := sub_ne_zero.mpr M.nonzero

theorem bot_ne (i : Fin d) : M.bot (u i) ≠ 0 :=
  denominator_ne M.nonzero (M.action i)

theorem move_at (i : Fin d) : M.move (u i) = u (M.perm i) :=
  (div_eq_iff (M.bot_ne i)).mpr (M.action i)

theorem move_list (hv : v ∈ reorderings u) : M.move ∘ v ∈ reorderings u := by
  obtain ⟨π,rfl⟩ := mem_reorderings.mp hv
  exact mem_reorderings.mpr ⟨π.trans M.perm,funext fun i ↦ M.move_at (π i)⟩

theorem bot_list (hv : v ∈ reorderings u) (i : Fin d) : M.bot (v i) ≠ 0 := by
  obtain ⟨π,rfl⟩ := mem_reorderings.mp hv
  exact M.bot_ne (π i)

theorem match_list (hv : v ∈ reorderings u) (i : Fin d) :
    M.top (v i) = M.move (v i)*M.bot (v i) :=
  (div_mul_cancel₀ _ (M.bot_list hv i)).symm

theorem top_bot (x y : ℂ) :
    M.top x*M.bot y - M.top y*M.bot x = M.det * σ (x-y) := by
  rw [map_sub]
  unfold top bot det
  ring

theorem top_ne {x} (h : M.bot x = 0) : M.top x ≠ 0 := by
  intro hh
  apply M.det_ne
  unfold bot at h
  unfold top at hh
  unfold det
  linear_combination M.A*h - M.C*hh

theorem move_diff {x y : ℂ} (hx : M.bot x ≠ 0) (hy : M.bot y ≠ 0) :
    (M.move x - M.move y) * (M.bot x * M.bot y) = M.det * σ (x-y) := by
  rw [← M.top_bot x y]
  unfold move
  field_simp
  exact mul_comm _ _

theorem diff_list (hv : v ∈ reorderings u) (i j : Fin d) :
    (M.move (v i) - M.move (v j)) * (M.bot (v i) * M.bot (v j)) =
      M.det * σ (v i - v j) :=
  M.move_diff (M.bot_list hv i) (M.bot_list hv j)

theorem move_inj (hv : v ∈ lists u t) (hw : w ∈ lists u t)
    (he : M.move ∘ v = M.move ∘ w) : v = w := by
  funext i
  have h := M.move_diff (M.bot_list (mem_lists.mp hv).1 i)
    (M.bot_list (mem_lists.mp hw).1 i)
  rw [show M.move (v i) = M.move (w i) from congrFun he i,sub_self,zero_mul,
    eq_comm,mul_eq_zero,or_iff_right M.det_ne,map_eq_zero_iff σ σ.injective] at h
  exact sub_eq_zero.mp h

theorem move_lists (hv : v ∈ lists u t) : M.move ∘ v ∈ lists u (σ ∘ t) := by
  obtain ⟨hr,rfl⟩ := mem_lists.mp hv
  have he : M.move ∘ v ∈ images (σ ∘ v) :=
    (descent (RingHom.id ℂ) (σ ∘ v) (M.move ∘ v)).mpr
      ⟨_,_,_,_,M.nonzero,M.match_list hr⟩
  exact mem_lists.mpr ⟨M.move_list hr,(invariant_eq.mpr he).symm.trans (invariant_map _ _)⟩

theorem image (ht : (lists u t).Nonempty) :
    (lists u t).image (fun v ↦ M.move ∘ v) = lists u (σ ∘ t) := by
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.image_subset_iff.mpr fun _ hv ↦ M.move_lists hv
  obtain ⟨v,hv⟩ := ht
  rw [Finset.card_image_of_injOn (fun _ hv _ hw ↦ M.move_inj hv hw),
    lists_card hv,lists_card (M.move_lists hv)]

end Change

end FiniteHilbert.BinaryForms.Ordered
