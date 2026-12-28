import FiniteHilbert.OperatorStep

/-!
# An operator with large kernel and large image

Assume each eigenspace of D has codimension at least R. A product of
factors D-t can be chosen with both rank and nullity at least k
whenever 2k ≤ R+1. The auxiliary property P records any data that
survive multiplication by such factors.
-/
noncomputable section
open Module
namespace FiniteHilbert.Coordinates

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A D : Module.End ℂ V}

variable {R k : ℕ}

omit [FiniteDimensional ℂ V] in
theorem commute_step (h : ∀ v, A (D v) = D (A v)) (t : ℂ) (v : V) :
    (D-t • 1).comp A (D v) = D ((D-t • 1).comp A v) := by
  simp only [LinearMap.comp_apply,h,LinearMap.sub_apply,LinearMap.smul_apply,
    Module.End.one_apply,map_sub,map_smul]

theorem build_operator
    (hd : ∀ t : ℂ, finrank ℂ (D.eigenspace t) + R ≤ finrank ℂ V)
    (P : Module.End ℂ V → Prop) (hone : P 1)
    (hstep : ∀ A, P A → ∀ t, D.HasEigenvalue t → P ((D-t • 1).comp A))
    (hk : k ≤ R) :
    ∃ A, P A ∧ (∀ v, A (D v) = D (A v)) ∧ k ≤ finrank ℂ (LinearMap.ker A) ∧
      R ≤ finrank ℂ (LinearMap.range A) + (k-1) := by
  have hR : R ≤ finrank ℂ V := by have := hd 0; omega
  induction k with
  | zero =>
    refine ⟨1,hone,fun _ ↦ rfl,Nat.zero_le _,?_⟩
    have he : LinearMap.range (1 : Module.End ℂ V) = ⊤ :=
      LinearMap.range_eq_top.mpr (fun v ↦ ⟨v,rfl⟩)
    rw [he,finrank_top]
    exact hR
  | succ k ih =>
    obtain ⟨A,hp,hc,ha,hr⟩ := ih (by omega)
    rcases lt_or_eq_of_le ha with h|h
    · exact ⟨A,hp,hc,h,by omega⟩
    have hA := A.finrank_range_add_finrank_ker
    obtain ⟨t,ht,h₁,h₂⟩ := drop_rank hc (by omega)
    have hs := ((D-t • 1).comp A).finrank_range_add_finrank_ker
    have he := hd t
    exact ⟨_,hstep A hp t ht,commute_step hc t,by omega,by omega⟩

theorem balanced_operator
    (hd : ∀ t : ℂ, finrank ℂ (D.eigenspace t) + R ≤ finrank ℂ V)
    (P : Module.End ℂ V → Prop) (hone : P 1)
    (hstep : ∀ A, P A → ∀ t, D.HasEigenvalue t → P ((D-t • 1).comp A))
    (hk : 2*k ≤ R+1) :
    ∃ A, P A ∧ k ≤ finrank ℂ (LinearMap.range A) ∧ k ≤ finrank ℂ (LinearMap.ker A) := by
  obtain ⟨A,hp,_,h₁,h₂⟩ := build_operator hd P hone hstep (show k ≤ R by omega)
  exact ⟨A,hp,by omega,h₁⟩

end FiniteHilbert.Coordinates
