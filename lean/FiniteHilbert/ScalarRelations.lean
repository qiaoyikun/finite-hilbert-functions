import FiniteHilbert.ScalarVariation
import FiniteHilbert.ScalarKernel

/-!
# Full binary growth followed by ones

For any starting degree d at least two, the d mixed products of degree d
give all the equations. Only the first equation can take values outside
the last power.
-/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.ScalarTail
open Variation

variable {e d m p q : ℕ} (B : Frame e d m) (c : Coeff)

def chart (hd : 2 ≤ d) (he : d ≤ e) : Chart (law B c) (two (W B c)) B :=
  pairChart B _ _ xp yp (comm B c) (assoc B c hd he) (mul B c hd he) pos (W_basis B c)

def rate (p q : ℕ) := vary (law B c) (two (W B c)) ![p,q]

def error (q : ℕ) := rate B c (d-q) q - c q • rate B c e 0

def relations : Images 2 m →ₗ[ℂ] (Fin d → Vec m) :=
  LinearMap.pi fun i ↦ error B c (i.val+1)

variable {B c}
variable (hd : 2 ≤ d) (he : d ≤ e)

theorem pure_agree (u : Images 2 m) (hp : 0 < p) (hp' : p ≤ e) :
    (chart B c hd he).Agree u ![p,0] := by
  have h := (chart B c hd he).agree_label u (.inl ⟨p-1,by omega⟩)
  change (chart B c hd he).Agree u ![p-1+1,0] at h
  rwa [Nat.sub_add_cancel hp] at h

theorem mixed_agree (u : Images 2 m) (hq : 0 < q) (hl : p+q < d) :
    (chart B c hd he).Agree u ![p,q] := by
  let i : Idx e d := .inr (mixed p q hq hl)
  have h := (chart B c hd he).agree_label u i
  change (chart B c hd he).Agree u ![xp i,yp i] at h
  rwa [show xp i = p from xp_mixed hq hl,show yp i = q from yp_mixed hq hl] at h

theorem edge_agree (u : Images 2 m) (hq : 0 < q) (hl : p+q = d) :
    (chart B c hd he).Agree u ![p,q] ↔ error B c q u = 0 := by
  have ht := pure_agree (B := B) (c := c) hd he u (show 0 < e by omega) le_rfl
  rw [Chart.Agree,two_pair,W_zero] at ht
  rw [Chart.Agree,two_pair,W_edge B c hq hl,map_smul,ht,error,sub_apply,smul_apply,
    sub_eq_zero,show d-q = p by omega]
  exact eq_comm

theorem last_rank (B : Frame e d m) (c : Coeff) (hd : 2 ≤ d) (he : d ≤ e)
    (t : ℕ) (ht : d-1 ≤ t) : finrank ℂ (powerFromOne (law B c) t) = e-t := by
  let f : Fin (e-t) ≃ {i : Idx e d // t ≤ degree i} :=
    { toFun := fun i ↦ ⟨.inl ⟨i.val+t,by omega⟩,show t ≤ i.val+t by omega⟩
      invFun := fun i ↦ ⟨degree i.val-t,by
        rcases i with ⟨i|⟨j,i⟩,h⟩
        · change t ≤ i.val at h
          change i.val-t < e-t
          omega
        · change t ≤ j.val at h
          omega⟩
      left_inv := fun i ↦ Fin.ext (by simp [degree])
      right_inv := fun i ↦ by
        rcases i with ⟨i|⟨j,i⟩,h⟩
        · change t ≤ i.val at h
          apply Subtype.ext
          exact congrArg Sum.inl (Fin.ext (show i.val-t+t = i.val by omega))
        · change t ≤ j.val at h
          omega }
  rw [powers B c hd he,Words.layer_rank,← Nat.card_congr f,Nat.card_fin]

theorem stop_power (B : Frame e d m) (c : Coeff) (hd : 2 ≤ d) (he : d ≤ e) :
    powerFromOne (law B c) e = ⊥ := by
  rw [← Submodule.finrank_eq_zero,last_rank B c hd he _ (by omega),Nat.sub_self]

theorem all_relations (u : Images 2 m) (hu : relations B c u = 0) (hq : 0 < q)
    (hq' : q ≤ d) : (chart B c hd he).Agree u ![d-q,q] := by
  rw [edge_agree hd he u hq (Nat.sub_add_cancel hq')]
  have hh : error B c (q-1+1) u = 0 := congrFun hu ⟨q-1,by omega⟩
  rwa [Nat.sub_add_cancel hq] at hh

theorem agree_above (u : Images 2 m) (hu : relations B c u = 0) (hq : 0 < q)
    (hl : d < p+q) : (chart B c hd he).Agree u ![p,q] := by
  let j := min d q
  have hj : 0 < j := by unfold j; omega
  have hj' : j ≤ d := min_le_left _ _
  have hq' : j ≤ q := min_le_right _ _
  have hh : d-j ≤ p := by unfold j; omega
  have heq : ![p,q] = ![d-j,j] + ![p-(d-j),q-j] := by
    rw [add_two,Nat.add_sub_of_le hh,Nat.add_sub_of_le hq']
  rw [heq]
  refine (chart B c hd he).agree_multiple (stop_power B c hd he) (by omega)
    (pair_ne (by omega)) (pair_ne (by omega)) (all_relations hd he u hu hj hj')
    (pure_agree hd he u (show 0 < e by omega) le_rfl) (degree_two _ _) (c := c j) ?_
  rw [two_pair,two_pair,W_edge B c hj (Nat.sub_add_cancel hj'),W_zero]

theorem relations_iff (u : Images 2 m) :
    relations B c u = 0 ↔ ∀ v, v ≠ 0 → (chart B c hd he).Agree u v := by
  rw [pair_forall]
  constructor
  · intro hu p q h₀
    by_cases hm : e < p+q
    · exact (chart B c hd he).agree_high (stop_power B c hd he) u (by rwa [degree_two])
    rcases Nat.eq_zero_or_pos q with rfl|hq
    · exact pure_agree hd he u h₀ (by omega)
    rcases lt_trichotomy (p+q) d with hl|hl|hl
    · exact mixed_agree hd he u hq hl
    · rw [show p = d-q by omega]
      exact all_relations hd he u hu hq (by omega)
    exact agree_above hd he u hu hq hl
  intro hi
  funext i
  exact (edge_agree hd he u (Nat.succ_pos i.val) (Nat.sub_add_cancel i.isLt)).mp
    (hi _ _ (by omega))

theorem test_rank (B : Frame e d m) (c : Coeff) (hd : 2 ≤ d) (he : d ≤ e) :
    finrank ℂ (range (chart B c hd he).test) = finrank ℂ (range (relations B c)) :=
  (chart B c hd he).rank_eq _ (relations_iff hd he)

end FiniteHilbert.ScalarTail
