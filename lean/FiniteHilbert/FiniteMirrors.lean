import FiniteHilbert.MirrorWeight

/-!
# A nonempty finite spectrum has at most one center of reflection
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

variable {n : ℕ} {T : Square n} {a : ℂ}

theorem mirror_unique {S : Set ℂ} (hf : S.Finite) (hne : S.Nonempty) {t s : ℂ}
    (ht : ∀ x ∈ S, 2*t-x ∈ S) (hs : ∀ x ∈ S, 2*s-x ∈ S) : t = s := by
  by_contra h
  obtain ⟨x,hx⟩ := hne
  let f : ℕ → ℂ := fun i ↦ x + (i : ℂ)*(2*(t-s))
  have hi : Function.Injective f := by
    intro i j he
    have hq : (i : ℂ) = (j : ℂ) :=
      mul_right_cancel₀ (mul_ne_zero two_ne_zero (sub_ne_zero.mpr h)) (add_left_cancel he)
    exact_mod_cast hq
  apply Set.infinite_range_of_injective hi
  apply hf.subset
  rintro _ ⟨i,rfl⟩
  induction i with
  | zero => simpa [f]
  | succ i ih =>
    rw [show f (i+1) = 2*t - (2*s - f i) by simp only [f,Nat.cast_add,Nat.cast_one]; ring]
    exact ht _ (hs _ ih)

theorem pos_iff (T : Square n) (t : ℂ) :
    0 < mult T t ↔ (letters T).HasEigenvalue (t/2) := by
  rw [Module.End.hasEigenvalue_iff,Module.End.eigenspace_def,Ne,
    ← Submodule.finrank_eq_zero]
  exact Nat.pos_iff_ne_zero

theorem finite_weights (T : Square n) : {s | 0 < mult T s}.Finite := by
  apply ((letters T).finite_hasEigenvalue.image (fun x ↦ 2*x)).subset
  intro x hx
  exact ⟨x/2,(pos_iff T x).mp hx,by ring⟩

def Reflects (T : Square n) (t : ℂ) : Prop :=
  ∀ s, 0 < mult T s → 0 < mult T (2*t-s)

theorem center_unique (T : Square n) {t s : ℂ} (hn : 0 < n)
    (ht : Reflects T t) (hs : Reflects T s) : t = s := by
  letI : Nontrivial (Vec n) := finrank_pos_iff.mp
    (show 0 < finrank ℂ (Vec n) by rw [Module.finrank_pi,Fintype.card_fin]; exact hn)
  obtain ⟨x,hx⟩ := (letters T).exists_eigenvalue
  have hne : {s | 0 < mult T s}.Nonempty := by
    refine ⟨2*x,(pos_iff T _).mpr ?_⟩
    rwa [show 2*x/2=x by ring]
  exact mirror_unique (finite_weights T) hne ht hs

end FiniteHilbert.Terminal.Quadrics
