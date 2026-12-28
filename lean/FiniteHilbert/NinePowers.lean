import FiniteHilbert.NineTable

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Nine
open Spine

variable {e m i j k : ℕ} (B : BasisAt e m) (D : Data)

def wt : Key e → ℕ
  | .inl i => i.val
  | .inr .w => 1
  | _ => 0

theorem P_mem (h : i < j) : P B j ∈ Words.layer B wt i := by
  by_cases hl : j ≤ e
  · rw [P,dif_pos ⟨by omega,hl⟩]
    exact Words.word_mem _ _ _ (by simp only [wt];omega)
  rw [P_stop B (by omega)]
  exact Submodule.zero_mem _

theorem reach (h : i < j) : P B j ∈ powerFromOne (law B D) i := by
  induction i generalizing j with
  | zero => exact Submodule.mem_top
  | succ i ih =>
    have hh := law_mul_mem (P B 1) (ih (by omega : i < j-1))
    rw [mul_P B D (by omega) (by omega),show 1+(j-1)=j by omega] at hh
    exact hh

theorem W_mem (he : 3 ≤ e) (hD : Valid D) : W B ∈ powerFromOne (law B D) 1 := by
  let U := powerFromOne (law B D) 1
  have hw {a : ℂ} (ha : a ≠ 0) (h : a • W B ∈ U) : W B ∈ U := by
    simpa only [inv_smul_smul₀ ha] using U.smul_mem a⁻¹ h
  have h (u v) : law B D u v ∈ U := law_mul_mem _ Submodule.mem_top
  have hx : X B ∈ U := reach _ _ (by omega)
  have hp : P B (e-1) ∈ U := reach _ _ (by omega)
  have h1 (s) : first D s • W B ∈ U := by
    simpa only [P_side B D he (by decide : 0 < 1),mixed,if_true] using h (P B 1) (B (.inr s))
  have h2 (s t) : prod B D s t ∈ U := by simpa only [mul_side] using h (B (.inr s)) (B (.inr t))
  rcases hD.1 with ha|hb|hc|hd|hl
  · exact hw ha (h1 .y)
  · exact hw hb (h1 .z)
  · apply hw hc
    simpa only [prod,add_sub_cancel_right] using
      U.sub_mem (U.sub_mem (h2 .y .y) (U.smul_mem D.f hx)) (U.smul_mem (D.a*D.p) hp)
  · apply hw hd
    simpa only [prod,add_sub_cancel_right] using U.sub_mem (h2 .y .z) (U.smul_mem D.g hx)
  apply hw hl
  simpa only [prod,add_sub_cancel_right] using U.sub_mem (h2 .z .z) (U.smul_mem D.j hx)

theorem entry_mem (he : 3 ≤ e) (a b : Key e) :
    entry B D a b ∈ Words.layer B wt (wt b+1) := by
  have hw : W B ∈ Words.layer B wt 1 := Words.word_mem _ _ _ le_rfl
  rcases a with a|a <;> rcases b with b|b <;> rw [entry]
  · exact P_mem B (by simp only [wt];omega)
  · cases b <;> simp only [mixed,first,wt] <;> split_ifs <;>
      first | exact Submodule.zero_mem _ | exact Submodule.smul_mem _ _ hw |
        rw [zero_smul];exact Submodule.zero_mem _
  · rw [mixed]
    split
    · rename_i h
      rw [wt,h]
      exact Submodule.smul_mem _ _ hw
    exact Submodule.zero_mem _
  cases a <;> cases b <;> simp only [prod,wt,X] <;>
    repeat' first | apply Submodule.add_mem | apply Submodule.smul_mem |
      exact Submodule.zero_mem _ | exact hw | exact P_mem B (by omega)

theorem powers (he : 3 ≤ e) (hD : Valid D) (t : ℕ) :
    powerFromOne (law B D) t = Words.layer B wt t := by
  apply Words.powers
  · intro a b
    rw [law_basis]
    exact entry_mem B D he _ _
  rintro (i|i) t ht
  · rw [← P_basis]
    rw [wt] at ht
    exact reach B D (by omega)
  cases t
  · exact Submodule.mem_top
  cases i <;> simp [wt] at ht
  subst_vars
  exact W_mem B D he hD

theorem tail (he : 3 ≤ e) (hD : Valid D) : Tail B (law B D) 3 := by
  refine ⟨by decide,comm _ _,fun _ _ ↦ mul_P B D,fun _ hi ↦ P_kill B D he (by omega),?_⟩
  rw [powers _ _ he hD,Words.layer,Submodule.span_le]
  rintro _ ⟨a|a,ha,rfl⟩
  · change 2 ≤ a.val at ha
    exact Submodule.subset_span ⟨a.val+1,by change 3 ≤ a.val+1;omega,P_basis B a⟩
  change 2 ≤ wt (e := e) (.inr a) at ha
  cases a <;> simp [wt] at ha

theorem kernel_two (he : 3 ≤ e) : LinearMap.ker (law B D (P B 2)) = K B 2 :=
  kernel_of_shift B _ (by decide) (fun _ _ ↦ mul_P B D) (P_kill B D he le_rfl)

theorem mem_of_one (he : 3 ≤ e) (hD : Valid D) {H : HF} (B : BasisAt e (radicalDim H))
    (h : law B D ∈ HilbertModality.X H) {E : Data} (hE : Valid E) :
    law B E ∈ HilbertModality.X H := by
  obtain ⟨hw,_,_,hn,hr⟩ := h
  refine ⟨hw,comm _ _,assoc B E he hE,?_,?_⟩
  · rwa [powers B E he hE,← powers B D he hD]
  intro t ht
  rw [powers B E he hE,← powers B D he hD,hr t ht]

end FiniteHilbert.Nine
