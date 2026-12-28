import FiniteHilbert.PencilQuestions

/-! Both algebra orders realize the sharp recognition criterion. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal FiniteHilbert.Diagrams
namespace FiniteHilbert.Segre.Four

open CofiniteDiagram
open BinaryForms (subdiagram)

variable {H : HF} (P : Panel H) {S : Set (Classes H)} {n : ℕ}
variable {ι : Type*} (d : ι → ℕ)

def probeAt (H : HF) (d : ι → ℕ) (l : ι) := d l + offset H

theorem Panel.sees_iff (i : Fin 21) (z : ι) :
    probes (probeAt H d) Set.univ (P.labels (.core i)) z ↔ sees i (d z) := by
  constructor
  · rintro ⟨x,_,h,h₁,h₂⟩
    obtain ⟨w,rfl⟩ := P.labels.surjective x
    rw [P.orbit,probeAt,add_left_inj] at h
    rw [P.labels.le_iff_le] at h₁ h₂
    cases w with
    | core j => exact Or.inl ⟨j,h,h₁,h₂⟩
    | moving t => exact Or.inr ⟨h.symm,h₁⟩
  rintro (⟨j,h,h₁,h₂⟩|⟨h,h₁⟩)
  · exact ⟨P.labels (.core j),Set.mem_univ _,(P.orbit _).trans (congrArg (· + offset H) h),
      fun e ↦ h₁ (P.labels.le_iff_le.mp e),fun e ↦ h₂ (P.labels.le_iff_le.mp e)⟩
  exact ⟨P.labels (.moving (chart 0)),Set.mem_univ _,
    (P.orbit _).trans (congrArg (· + offset H) h.symm),
    fun e ↦ h₁ (P.labels.le_iff_le.mp e),fun e ↦ P.labels.le_iff_le.mp e⟩

theorem Panel.moving_probe (t : Parameter) (z : ι) :
    probes (probeAt H d) Set.univ (P.labels (.moving t)) z ↔
      ∃ j, fixedDim j = d z ∧ ¬ Under j 1 := by
  constructor
  · rintro ⟨x,_,h,h₁,h₂⟩
    obtain ⟨w,rfl⟩ := P.labels.surjective x
    rw [P.orbit,probeAt,add_left_inj] at h
    rw [P.labels.le_iff_le] at h₂
    cases w with
    | core j => exact ⟨j,h,h₂⟩
    | moving _ => exact ⟨0,h,by decide⟩
  rintro ⟨j,h,hj⟩
  exact ⟨P.labels (.core j),Set.mem_univ _,(P.orbit _).trans (congrArg (· + offset H) h),
    fun e ↦ P.labels.le_iff_le.mp e,fun e ↦ hj (P.labels.le_iff_le.mp e)⟩

def mark : Vertex → Option (Fin 21)
  | .core i => some i
  | .moving _ => none

def Panel.recognizes : Prop := ∀ v w,
  (orbitDimension (P.labels v) = orbitDimension (P.labels w) ∧
    probes (probeAt H d) Set.univ (P.labels v) = probes (probeAt H d) Set.univ (P.labels w)) ↔
      mark v = mark w

theorem Panel.core_moving (hc : complete d) (i : Fin 21) (t : Parameter)
    (he : orbitDimension (P.labels (.core i)) = orbitDimension (P.labels (.moving t))) :
    probes (probeAt H d) Set.univ (P.labels (.core i)) ≠
      probes (probeAt H d) Set.univ (P.labels (.moving t)) := by
  rw [P.orbit,P.orbit,add_left_inj] at he
  have hi : i = 0 := (by decide : ∀ j, fixedDim j = 15 → j = 0) i he
  subst i
  obtain ⟨l,hl⟩ := complete_iff.mp hc 3
  have hk : d l = 12 := List.mem_singleton.mp hl
  intro hp
  have h := congrFun hp l
  rw [eq_iff_iff,P.sees_iff,P.moving_probe,hk] at h
  exact (show ¬ sees 0 12 by decide) (h.mpr ⟨8,rfl,by decide⟩)

theorem Panel.recognizes_iff : P.recognizes d ↔ ∀ l, ∃ z, d z ∈ choices l := by
  rw [← complete_iff]
  constructor
  · intro h i j he hp
    apply Option.some.inj
    apply (h (.core i) (.core j)).mp
    rw [P.orbit,P.orbit,add_left_inj]
    refine ⟨he,funext fun z ↦ propext ?_⟩
    rw [P.sees_iff,P.sees_iff]
    exact hp _
  intro h v w
  cases v with
  | core i =>
    cases w with
    | core j =>
      rw [P.orbit,P.orbit,add_left_inj,mark,mark,Option.some.injEq]
      constructor
      · rintro ⟨he,hp⟩
        apply h i j he
        intro z
        rw [← P.sees_iff,← P.sees_iff,hp]
      rintro rfl
      exact ⟨rfl,rfl⟩
    | moving t => exact iff_of_false (fun ⟨he,hp⟩ ↦ P.core_moving d h i t he hp) (by simp [mark])
  | moving t =>
    cases w with
    | core i =>
      exact iff_of_false (fun ⟨he,hp⟩ ↦ P.core_moving d h i t he.symm hp.symm) (by simp [mark])
    | moving s =>
      refine iff_of_true ⟨?_,funext fun z ↦ propext ?_⟩ rfl
      · rw [P.orbit,P.orbit]
        rfl
      rw [P.moving_probe,P.moving_probe]

end FiniteHilbert.Segre.Four
