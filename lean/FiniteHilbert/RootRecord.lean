import FiniteHilbert.SpectrumLift
import FiniteHilbert.UnmovedKernel

/-!
# The scalar needed for a pair of opposite roots

When at least one of the roots survives in the next image, the
existing record already determines both roots.
-/
noncomputable section
open Module FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Quadrics.Strings

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U : Submodule ℂ V} {a b : ℂ}

def remembers (h : Stable A U) (Z : Set ℂ) : Prop :=
  ∀ b, Root (part h) b → pinned Z b

omit [FiniteDimensional ℂ V] in
theorem pin_neg {Z : Set ℂ} (hp : pinned Z a) : pinned Z (-a) :=
  fun σ hσ ↦ by rw [map_neg,hp σ hσ]

omit [FiniteDimensional ℂ V] in
theorem remembers_mono {Z Y : Set ℂ} {h : Stable A U} (hr : remembers h Z)
    (hi : Z ⊆ Y) : remembers h Y := fun b hb ↦ pinned_mono (hr b hb) hi

theorem remembers_of_shift {Z : Set ℂ} {h : Stable A U}
    (hr : remembers (h.shifted a) Z) (hp : pinned Z a) : remembers h Z := by
  intro b hb
  by_cases e : b = a
  · rwa [e]
  exact hr b (show 0 < nullity (factor (part (h.shifted a)) b) from
    (nullity_retained h e).symm ▸ (show 0 < nullity (factor (part h) b) from hb))

def survives (h : Stable A U) (a : ℂ) :=
  Root (part ((h.shifted a).shifted (-a))) a ∨ Root (part ((h.shifted a).shifted (-a))) (-a)

omit [FiniteDimensional ℂ V] in
theorem root_record {Z : Set ℂ} (h : Stable A U) (a : ℂ) (hz : Z.Finite)
    (hr : remembers ((h.shifted a).shifted (-a)) Z) :
    ∃ X : Set ℂ, X.Finite ∧ Z ⊆ X ∧ pinned X a ∧
      X.ncard ≤ Z.ncard + (if survives h a then 0 else 1) := by
  by_cases he : survives h a
  · refine ⟨Z,hz,Set.Subset.rfl,?_,by simp [he]⟩
    rcases he with h₁|h₂
    · exact hr a h₁
    simpa using pin_neg (hr (-a) h₂)
  exact ⟨insert a Z,hz.insert _,Set.subset_insert _ _,pinned_mem (Set.mem_insert _ _),
    by simpa [he] using Set.ncard_insert_le a Z⟩

theorem new_payment {x y u v : ℕ} {p : Prop} [Decidable p] (hx : 0 < x)
    (h : ¬p → u = x ∧ v = y) :
    (if p then 0 else 1) + 2*(x*y) ≤ x^2+y^2+u*v := by
  split_ifs with he
  · nlinarith [sq_nonneg ((x:ℤ)-y)]
  obtain ⟨rfl,rfl⟩ := h he
  rcases Nat.eq_zero_or_pos v with h₀|h₀
  · subst v
    nlinarith
  nlinarith [sq_nonneg ((u:ℤ)-v),Nat.mul_pos hx h₀]

variable {ι : Type} [Fintype ι] (C : Transport V ι)

theorem extend_record {Z : Set ℂ} (h : Stable A U) (ha : a ≠ 0) (hz : Z.Finite)
    (hr : remembers ((h.shifted a).shifted (-a)) Z)
    (hc : C.records A ((U.map (factor A a)).map (factor A (-a))) Z) :
    ∃ X : Set ℂ, X.Finite ∧ remembers h X ∧ C.records A U X ∧
      X.ncard + (finrank ℂ ((U.map (factor A a)).map (factor A (-a))))^2 +
        (nullity (factor (part h) a))^2 + (nullity (factor (part h) (-a)))^2 ≤
          Z.ncard + (if survives h a then 0 else 1) + (finrank ℂ U)^2 := by
  obtain ⟨Y,hy,hz',hp,hs⟩ := root_record h a hz hr
  obtain ⟨X,hx,hm,hc',hk⟩ := lift_pinned_pair C h ha hy hp
    (fun σ he hf ↦ hc σ he (fun z hh ↦ hf z (hz' hh)))
  refine ⟨X,hx,?_,hc',hk.trans (Nat.add_le_add_right hs _)⟩
  apply remembers_mono _ hm
  apply remembers_of_shift (h := h) _ hp
  exact remembers_of_shift (h := h.shifted a) (remembers_mono hr hz') (pin_neg hp)

end FiniteHilbert.Terminal.Quadrics.Strings
