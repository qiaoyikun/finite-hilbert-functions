import FiniteHilbert.TernaryVariation

/-!
# Dimension contributions of the ternary equations

Varying y and z independently by pure powers fills two copies of the
tail. The seven remaining equations have values in the socle line.
-/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Twelve
open Spine Variation

variable {s p q r : ℕ} (B : FrameAt s) (C : Pair)

theorem first_apply (v w : Vec (dim s)) :
    first B C ![0,v,w] = (law B C (P B 2) v,law B C (P B 2) w) := by
  change (error B C 1 0 ![0,v,w],error B C 0 1 ![0,v,w]) = _
  rw [error,error,sub_apply,sub_apply,smul_apply,smul_apply]
  rw [show C.entry 0 1 = 0 by rfl,show C.entry 1 0 = 0 by rfl,
    zero_smul,sub_zero,sub_zero,rate,rate,
    vary_three _ _ _ (by decide),vary_three _ _ _ (by decide)]
  norm_num [W_pure]
  rfl

theorem first_rank : finrank ℂ (range (first B C)) = 2*(s+2) := by
  have hh (i j : ℕ) (h : i+j = 1) :
      range (error B C i j) ≤ powerFromOne (law B C) 2 := by
    rintro _ ⟨u,rfl⟩
    rw [error,sub_apply,smul_apply]
    exact Submodule.sub_mem _
      ((words B C).filtration u (m := ![3-(i+j),i,j]) (by rw [degree_three]; omega)).2
      (Submodule.smul_mem _ _ ((words B C).filtration u (m := ![s+4,0,0])
        (by rw [degree_three]; omega)).2)
  have hg : powerFromOne (law B C) 2 ≤ range (error B C 1 0) := by
    apply le_trans (tail B C (by omega)).span
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change 3 ≤ i at hi
    refine ⟨![0,P B (i-2),0],?_⟩
    have he := congrArg Prod.fst (first_apply B C (P B (i-2)) 0)
    simp only [(tail B C (by omega)).prod 2 _ (by decide) (by omega : 0 < i-2),
      Nat.add_sub_of_le (by omega : 2 ≤ i)] at he
    exact he
  have hm : (ker (error B C 1 0)).map (error B C 0 1) = powerFromOne (law B C) 2 := by
    apply le_antisymm
    · rintro _ ⟨u,_,rfl⟩
      exact hh 0 1 rfl ⟨u,rfl⟩
    apply le_trans (tail B C (by omega)).span
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change 3 ≤ i at hi
    have he := first_apply B C 0 (P B (i-2))
    rw [map_zero,(tail B C (by omega)).prod _ _ (by decide) (by omega),
      Nat.add_sub_of_le (by omega : 2 ≤ i)] at he
    exact ⟨![0,0,P B (i-2)],mem_ker.mpr (congrArg Prod.fst he),congrArg Prod.snd he⟩
  rw [first,rank_prod,hm,le_antisymm (hh 1 0 rfl) hg,tail_dim,two_mul]

theorem top_mem : P B (s+4) ∈ powerFromOne (law B C) (s+3) := by
  rw [← W_pure B C]
  exact reach B C (by omega) (by omega)

/-- The same argument bounds the remaining equations by zero at the
zero pair and by a line for any other pair. -/
def Supports (S : Submodule ℂ (Vec (dim s))) : Prop :=
  (∀ a b, C.entry a b = 0) ∨ powerFromOne (law B C) (s+3) ≤ S

variable {S : Submodule ℂ (Vec (dim s))}

theorem supports_entry (h : Supports B C S) {v : Vec (dim s)}
    (hv : v ∈ powerFromOne (law B C) (s+3)) (i j : ℕ) : C.entry i j • v ∈ S := by
  rcases h with h|h
  · rw [h,zero_smul]
    exact S.zero_mem
  exact S.smul_mem _ (h hv)

theorem last_product (h : Supports B C S) (hq : 0 < q+r) (hl : 2 ≤ p+q+r)
    (v : Vec (dim s)) : law B C (W B C p q r) v ∈ S := by
  apply basis_image B _ _ v
  intro i
  have hi := pos i
  unfold size at hi
  rw [← W_basis B C i,mul B C (by omega) (by omega) hi]
  by_cases he : p+xp i+(q+yp i)+(r+zp i) = 3
  · rw [W_edge B C (by omega) he]
    exact supports_entry B C h (top_mem B C) _ _
  rw [W_stop B C (by omega) (by omega)]
  exact S.zero_mem

theorem error_mem (h : Supports B C S) (u : Input s) (hl : 2 ≤ q+r) (hu : q+r ≤ 3) :
    error B C q r u ∈ S := by
  rw [error,sub_apply,smul_apply,rate,vary_three _ _ _ (by omega)]
  refine S.sub_mem (S.add_mem (S.add_mem (S.smul_mem _ ?_) (S.smul_mem _ ?_))
    (S.smul_mem _ ?_)) (supports_entry B C h ?_ _ _)
  · exact last_product B C h (by omega) (by omega) _
  · exact last_product B C h (by omega) (by omega) _
  · exact last_product B C h (by omega) (by omega) _
  exact ((words B C).filtration u (m := ![s+4,0,0]) (by rw [degree_three]; omega)).2

theorem rest_bound (h : Supports B C S) :
    finrank ℂ (range (rest B C)) ≤ 7 * finrank ℂ S := by
  have hs (u : Input s) (i : Fin 7) : rest B C u i ∈ S :=
    error_mem B C h u (transverse_bounds i).1 (transverse_bounds i).2
  simpa using rank_pi_bound (rest B C) (fun _ ↦ S) hs

theorem upper : finrank ℂ (range (relations B C)) ≤ 2*(s+2)+7 := by
  have hr : finrank ℂ (powerFromOne (law B C) (s+3)) = 1 := by
    rw [powers B C (by omega),Words.layer_rank]
    let i : Key (s+4) := .inl (Fin.last (s+3))
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨i,by simp [i,wt,size,xp,yp,zp]⟩,?_⟩
    rintro ⟨j|j,h⟩
    · change s+3 ≤ j.val+1+0+0-1 at h
      apply Subtype.ext
      exact congrArg Sum.inl (Fin.ext (show j.val = s+3 by omega))
    change s+3 ≤ wt (.inr j : Key (s+4)) at h
    cases j <;> simp [wt,size,xp,yp,zp] at h
  rw [relations]
  apply (rank_prod_le _ _).trans
  rw [first_rank]
  apply Nat.add_le_add_left
  simpa only [hr,mul_one] using rest_bound B C
    (show Supports B C (powerFromOne (law B C) (s+3)) from .inr le_rfl)

theorem at_zero (hz : ∀ a b, C.entry a b = 0) :
    finrank ℂ (range (relations B C)) = 2*(s+2) := by
  have hh := rest_bound B C (S := ⊥) (.inl hz)
  rw [finrank_bot,mul_zero] at hh
  apply le_antisymm
  · exact (rank_prod_le _ _).trans (by rw [first_rank]; omega)
  rw [relations,rank_prod,first_rank]
  omega

end FiniteHilbert.Twelve
