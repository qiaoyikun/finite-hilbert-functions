import FiniteHilbert.SevenProducts

/-! The extra vector belongs to the third radical power precisely when the leading triple is nonzero. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Seven
open Spine

variable {e m p q t : ℕ} (B : BasisAt e m) {D : Data}

def wt (i : Key e) := size i - 1

theorem R_mem (hD : Valid D) {U : Submodule ℂ (Vec m)}
    (h : ∀ p q, 0 < q → p+q=3 → W B D p q ∈ U)
    (hp : P B (e-1) ∈ U) (hx : X B ∈ U) : R B ∈ U := by
  have hh : ∃ p q, 0 < q ∧ p+q = 3 ∧ D.Q q ≠ 0 := by
    rcases hD with hD|hD|hD
    · exact ⟨2,1,by decide,rfl,hD⟩
    · exact ⟨1,2,by decide,rfl,hD⟩
    exact ⟨0,3,by decide,rfl,hD⟩
  obtain ⟨i,j,hj,ht,hn⟩ := hh
  have hv := h i j hj ht
  rw [W_three B D hj ht] at hv
  have hu : D.Q j • R B ∈ U := by
    simpa only [add_sub_cancel_right] using U.sub_mem
      (U.sub_mem hv (U.smul_mem (D.U j) hx)) (U.smul_mem (D.Q (j-1)*D.d) hp)
  simpa only [inv_smul_smul₀ hn] using U.smul_mem (D.Q j)⁻¹ hu

variable (D)

theorem P_mem (h : t < p) : P B p ∈ Words.layer B wt t := by
  rcases le_or_gt p e with hu|hu
  · rw [P,dif_pos ⟨by omega,hu⟩]
    exact Words.word_mem _ _ _ (by simp only [wt,size,xp,yp];omega)
  rw [P_stop B hu]
  exact Submodule.zero_mem _

theorem W_mem (he : 5 ≤ e) (h : t < p+q) :
    W B D p q ∈ Words.layer B wt t := by
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · rw [W_pure]
    exact P_mem B (by omega)
  rcases lt_trichotomy (p+q) 3 with ht|ht|ht
  · obtain ⟨hx,hy,_⟩ := tag_ok (e := e) hq ht
    rw [W_low B D hq ht]
    exact Words.word_mem _ _ _ (by simp only [wt,size,hx,hy];omega)
  · rw [W_three _ _ hq ht]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ (P_mem B (by omega)))) (Submodule.smul_mem _ _ (P_mem B (by omega)))
    exact Words.word_mem _ _ _ (by simp only [wt,size,xp,yp];omega)
  rcases eq_or_lt_of_le (show 4 ≤ p+q from ht) with hl|hl
  · rw [W_four _ _ hq hl.symm]
    exact Submodule.smul_mem _ _ (P_mem B (by omega))
  rw [W_stop _ _ hq hl]
  exact Submodule.zero_mem _

theorem reach (he : 5 ≤ e) (h : t < p+q) :
    W B D p q ∈ powerFromOne (law B D) t := by
  induction t generalizing p q with
  | zero => exact Submodule.mem_top
  | succ t ih =>
    rcases p with _|p
    · rcases q with _|q
      · omega
      have hh := law_mul_mem (W B D 0 1) (ih (by omega : t < 0+q))
      rw [mul B D he (by omega) (by omega),Nat.add_comm 1 q] at hh
      exact hh
    have hh := law_mul_mem (W B D 1 0) (ih (by omega : t < p+q))
    rw [mul B D he (by omega) (by omega),Nat.add_comm 1 p,Nat.zero_add] at hh
    exact hh

theorem powers (he : 5 ≤ e) (hD : Valid D) (t : ℕ) :
    powerFromOne (law B D) t = Words.layer B wt t := by
  apply Words.powers
  · intro a b
    have ha := pos a
    have hb := pos b
    by_cases h : a = .inr .r
    · subst a
      rw [show B (.inr .r) = R B from rfl,law_R,timesR]
      split
      · rename_i h
        exact Submodule.smul_mem _ _ (P_mem B (by unfold wt size;omega))
      exact Submodule.zero_mem _
    by_cases h' : b = .inr .r
    · subst b
      rw [comm,show B (.inr .r) = R B from rfl,law_R,timesR]
      split
      · exact Submodule.smul_mem _ _ (P_mem B (by simp only [wt,size,xp,yp];omega))
      exact Submodule.zero_mem _
    rw [law_basis B D h h']
    unfold size at ha hb
    exact W_mem B D he (by unfold wt size;omega)
  intro a t ht
  by_cases ha : a = .inr .r
  · subst a
    change t ≤ 2 at ht
    refine R_mem B hD (fun _ _ _ hl ↦ reach B D he (by omega)) ?_ ?_
    · rw [← W_pure B D]
      exact reach B D he (by omega)
    rw [X,← W_pure B D]
    exact reach B D he (by omega)
  rw [← W_basis B D a ha]
  have hp := pos a
  unfold wt size at ht
  unfold size at hp
  exact reach B D he (by omega)

theorem mul_P (he : 5 ≤ e) (hp : 0 < p) (hq : 0 < q) :
    law B D (P B p) (P B q) = P B (p+q) := by
  rw [← W_pure B D,← W_pure B D q,mul _ _ he (by omega) (by omega),W_pure]

theorem side (he : 5 ≤ e) (hp : 3 ≤ p) (a) :
    law B D (P B p) (B (.inr a)) = 0 := by
  by_cases ha : a = .r
  · subst a;rw [comm];exact R_pure _ _ _
  rw [← W_pure B D,mul_basis B D he (by omega) _ (by simp [ha])]
  have hh : 0 < yp (e := e) (.inr a) := by cases a <;> simp [yp]
  exact W_kill B D (by omega) (by omega)

theorem tail (he : 5 ≤ e) (hD : Valid D) : Tail B (law B D) 4 := by
  refine ⟨by decide,comm B D,fun _ _ ↦ mul_P B D he,fun _ h ↦ side B D he (by omega),?_⟩
  rw [powers B D he hD,Words.layer,Submodule.span_le]
  rintro _ ⟨a|a,ha,rfl⟩
  · change 3 ≤ wt (e := e) (.inl a) at ha
    simp only [wt,size,xp,yp] at ha
    exact Submodule.subset_span ⟨a.val+1,by change 4 ≤ a.val+1;omega,P_basis B a⟩
  change 3 ≤ wt (e := e) (.inr a) at ha
  cases a <;> simp [wt,size,xp,yp] at ha

theorem mem_of_one (he : 5 ≤ e) (hD : Valid D) {H : HF} (B : BasisAt e (radicalDim H))
    (h : law B D ∈ HilbertModality.X H) {C : Data} (hC : Valid C) : law B C ∈ HilbertModality.X H := by
  obtain ⟨hw,_,_,hn,hr⟩ := h
  refine ⟨hw,comm _ _,assoc B C he,?_,?_⟩
  · rwa [powers B C he hC,← powers B D he hD]
  intro t ht
  rw [powers B C he hC,← powers B D he hD,hr t ht]

end FiniteHilbert.Seven
