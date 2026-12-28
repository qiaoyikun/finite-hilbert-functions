import FiniteHilbert.JordanLift
import FiniteHilbert.RootRecord

/-!
# A simultaneous bound for an operator and its chain-pair coefficients
-/
noncomputable section
open Module FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Quadrics.Strings

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U : Submodule ℂ V} {a b : ℂ}

variable {h : Stable A U}

theorem first_layer {F : Family h} {G : Family (h.shifted a)}
    {L : Family ((h.shifted a).shifted (-a))} (ha : a ≠ 0)
    (e : Tracks F a G) (f : Tracks G (-a) L) (hn : ¬survives h a) :
    singles F a = nullity (factor (part h) a) ∧
      singles F (-a) = nullity (factor (part h) (-a)) := by
  have hne : -a ≠ a := fun e ↦ ha (by linear_combination -e/2)
  have h₁ := count_length_one e
  have h₂ := count_length_one f
  unfold survives Root at hn
  rw [nullity_retained (h.shifted a) hne.symm] at hn
  have he : singles F (-a) = singles G (-a) := by
    have hh := e (short (-a)) (fun x h ↦ by simp [short,h])
    unfold singles
    rw [← hh]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hx : (F.block i).root = -a <;> simp [short,trim,hx,hne]
  rw [he]
  unfold singles
  rw [nullity_retained h hne] at h₂
  omega

variable {ι : Type} [Fintype ι] (C : Transport V ι)

def Recorded (h : Stable A U) : Prop :=
  ∃ (F : Family h) (Z : Set ℂ), Z.Finite ∧ remembers h Z ∧ C.records A U Z ∧
    2*Z.ncard + cost F ≤ 2*(finrank ℂ U)^2

theorem record_pair (h : Stable A U) (ha : a ≠ 0) (hp : 0 < nullity (factor (part h) a))
    (ih : Recorded C ((h.shifted a).shifted (-a))) : Recorded C h := by
  obtain ⟨L,Z,hz,hr,hc,hk⟩ := ih
  obtain ⟨G,f⟩ := extend (h := h.shifted a) L
  obtain ⟨F,e⟩ := extend (h := h) G
  obtain ⟨X,hx,hr',hc',he⟩ := extend_record C h ha hz hr hc
  refine ⟨F,X,hx,hr',hc',?_⟩
  have := cost_pair ha e f
  have := new_payment hp (first_layer ha e f)
  omega

theorem record_zero_root (h : Stable A U) (ih : Recorded C (h.shifted 0)) :
    Recorded C h := by
  obtain ⟨G,Z,hz,hr,hc,hk⟩ := ih
  obtain ⟨F,e⟩ := extend (h := h) G
  have hp : pinned Z 0 := fun σ _ ↦ map_zero σ
  obtain ⟨X,hx,hi,hc',he⟩ := lift_pinned C h hz hp hc
  refine ⟨F,X,hx,remembers_mono (remembers_of_shift (h := h) hr hp) hi,hc',?_⟩
  have := cost_zero e
  omega

omit [Fintype ι] in
theorem record_empty (h : Stable A U) (hn : finrank ℂ U = 0) : Recorded C h := by
  have hh : ∀ a, nullity (factor (part h) a) = 0 := by
    intro a
    have := shifted_rank h a
    omega
  have he : U = ⊥ := Submodule.finrank_eq_zero.mp hn
  let F : Family h := ⟨Fin 0,Fin.elim0,Fin.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0,
    fun i ↦ i.elim0,fun _ _ _ ↦ he.le.trans bot_le,fun a ↦ by simp [hh]⟩
  refine ⟨F,∅,Set.finite_empty,fun b hb ↦ ?_,?_,by simp [cost,F]⟩
  · exact False.elim (Nat.ne_of_gt hb (hh b))
  intro σ _ _ x hx
  rw [he,Submodule.mem_bot] at hx
  have h₀ : C.act σ (0 : V) = 0 := by simpa using C.sub σ (0 : V) 0
  rw [hx,map_zero,h₀,map_zero]

theorem record (h : Stable A U) : Recorded C h := by
  induction hn : finrank ℂ U using Nat.strong_induction_on generalizing U with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn'
    · exact record_empty C h hn
    rcases Nat.eq_zero_or_pos (nullity (part h)) with he|he
    · obtain ⟨a,ha,hh⟩ := nonzero_shift h (by omega) he
      apply record_pair C h ha hh
      have := shifted_rank h a
      have := paired_rank h ha
      exact ih (finrank ℂ ((U.map (factor A a)).map (factor A (-a)))) (by omega) _ rfl
    apply record_zero_root C h
    have hf := shifted_rank h 0
    rw [show factor (part h) 0 = part h by simp [factor]] at hf
    exact ih (finrank ℂ (U.map (factor A 0))) (by omega) _ rfl

end FiniteHilbert.Terminal.Quadrics.Strings
