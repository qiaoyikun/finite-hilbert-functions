import FiniteHilbert.FormCeiling
import FiniteHilbert.SurvivingLetters

/-!
# Two independent balanced forms need two distinct opposite pairs

In dimension four, if a cyclic operator has at least three distinct
eigenvalues, a single opposite pair cannot account for both forms.
The pair {0,0} is permitted.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U W : Submodule ℂ V} {a : ℂ}

def Thin (A : Module.End ℂ V) : Prop := ∀ a, nullity (factor A a) ≤ 1

def Root (A : Module.End ℂ V) (a : ℂ) : Prop := 0 < nullity (factor A a)

def Matched (A : Module.End ℂ V) (a : ℂ) : Prop := Root A a ∧ Root A (-a)

theorem Thin.rest (h : Stable A U) (hw : Stable A W) (hl : W ≤ U)
    (ht : Thin (part h)) : Thin (part hw) := by
  intro b
  apply le_trans _ (ht b)
  rw [shifted_nullity,shifted_nullity]
  exact Submodule.finrank_mono (inf_le_inf_right _ hl)

omit [FiniteDimensional ℂ V] in
theorem Thin.center (ht : Thin A) : nullity A ≤ 1 := by
  simpa only [factor,zero_smul,sub_zero] using ht 0

theorem root_exists (A : Module.End ℂ V) (hn : 0 < finrank ℂ V) :
    ∃ a, Root A a := by
  letI : Nontrivial V := finrank_pos_iff.mp hn
  obtain ⟨a,ha⟩ := A.exists_eigenvalue
  refine ⟨a,Nat.pos_of_ne_zero fun he ↦ Module.End.hasEigenvalue_iff.mp ha ?_⟩
  rw [Module.End.eigenspace_def]
  exact Submodule.finrank_eq_zero.mp he

theorem small_invertible (h : Stable A U) (ht : Thin (part h))
    (hn : finrank ℂ U ≤ 3) (hz : nullity (part h) = 0) :
    size (part h) false ≤ 1 := by
  by_cases h₂ : finrank ℂ U ≤ 2
  · exact form_two h h₂ (by omega)
  obtain ⟨a,ha⟩ := root_exists (part h) (by omega)
  have he : a ≠ 0 := by
    rintro rfl
    simp only [Root,factor,zero_smul,sub_zero,hz,lt_self_iff_false] at ha
  obtain ⟨W,hw,_,hm,hs,hh,_⟩ := peel h he
  have h₁ : nullity (factor (part h) a) = 1 := le_antisymm (ht a) ha
  rw [h₁,one_mul] at hs
  rcases Nat.eq_zero_or_pos (nullity (factor (part h) (-a))) with hl|hl
  · have := form_two hw (by omega) (by omega)
    omega
  have := form_one hw (by omega) (by omega)
  have := ht (-a)
  omega

def Many (A : Module.End ℂ V) : Prop :=
  ∀ a b, ∃ c, Root A c ∧ c ≠ a ∧ c ≠ b

def Collision (A : Module.End ℂ V) : Prop :=
  ∃ a b, Matched A a ∧ Matched A b ∧ b ≠ a ∧ b ≠ -a

theorem unpaired_loss (h : Stable A U) (ht : Thin (part h))
    (ha : Root (part h) a) (hn : ¬ Root (part h) (-a)) :
    ∃ (W : Submodule ℂ V) (hw : Stable A W), Thin (part hw) ∧
      finrank ℂ W + 1 = finrank ℂ U ∧
      size (part h) false ≤ size (part hw) false ∧
      nullity (part hw) = nullity (part h) ∧
      ∀ b : ℂ, b ≠ a → b ≠ -a → (Root (part hw) b ↔ Root (part h) b) := by
  have he : a ≠ 0 := by rintro rfl; rw [neg_zero] at hn; contradiction
  obtain ⟨W,hw,hl,hm,hs,hz,hk⟩ := peel h he
  have h₀ : nullity (factor (part h) (-a)) = 0 := Nat.eq_zero_of_not_pos hn
  have h₁ : nullity (factor (part h) a) = 1 := le_antisymm (ht a) ha
  rw [h₁,h₀,add_zero] at hm
  rw [h₀,mul_zero,add_zero] at hs
  exact ⟨W,hw,ht.rest h hw hl,hm,hs,hz,fun b hb hb' ↦ by
    unfold Root
    rw [hk b hb hb']⟩

theorem two_pairs (h : Stable A U) (ht : Thin (part h)) (hn : finrank ℂ U ≤ 4)
    (hm : Many (part h)) (hs : 2 ≤ size (part h) false) : Collision (part h) := by
  by_cases hh : ∀ a, Root (part h) a → Root (part h) (-a)
  · obtain ⟨a,ha,_,_⟩ := hm 0 0
    obtain ⟨b,hb,hb₁,hb₂⟩ := hm a (-a)
    exact ⟨a,b,⟨ha,hh a ha⟩,⟨hb,hh b hb⟩,hb₁,hb₂⟩
  push_neg at hh
  obtain ⟨a,ha,ha'⟩ := hh
  obtain ⟨W,hw,ht',hw',hs',hz,hr⟩ := unpaired_loss h ht ha ha'
  have h₀ : 0 < nullity (part h) := by
    by_contra! hz'
    have := small_invertible hw ht' (by omega) (by omega)
    omega
  obtain ⟨b,hb,hb₁,hb₂⟩ := hm a 0
  have hb' : b ≠ -a := fun h ↦ ha' (h ▸ hb)
  have hm' : Root (part h) (-b) := by
    by_contra he
    have h₁ : -b ≠ a := fun h ↦ hb' (by rw [← h,neg_neg])
    have h₂ : -b ≠ -a := fun h ↦ hb₁ (neg_injective h)
    obtain ⟨X,hx,ht'',hx',hs'',_⟩ := unpaired_loss hw ht' ((hr b hb₁ hb').mpr hb)
      (fun h ↦ he ((hr (-b) h₁ h₂).mp h))
    have := form_two hx (by omega) ht''.center
    omega
  have hc : Matched (part h) 0 := by
    simpa only [Matched,Root,neg_zero,factor,zero_smul,sub_zero,and_self]
  exact ⟨0,b,hc,⟨hb,hm'⟩,hb₂,by rwa [neg_zero]⟩

end FiniteHilbert.Terminal.Quadrics
