import FiniteHilbert.LetterSupport

/-!
# Repeated representations of a quadratic weight
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V] {A : Module.End ℂ V}
variable {n : ℕ} {T : Square n} {t : ℂ}

def TwoSums (S : Set ℂ) (t : ℂ) : Prop :=
  ∃ x y, x ∈ S ∧ 2*t-x ∈ S ∧ y ∈ S ∧ 2*t-y ∈ S ∧ y ≠ x ∧ y ≠ 2*t-x

variable [FiniteDimensional ℂ V]

theorem top_root (A : Module.End ℂ V) (a : ℂ) :
    nullity (factor (part (stable_top A)) a) = nullity (factor A a) := by
  rw [shifted_nullity,top_inf_eq]
  rfl

theorem root_shift (T : Square n) (t a : ℂ) :
    nullity (factor (part (stable_top (letters T - (t/2) • 1))) a) = mult T (t+2*a) := by
  rw [top_root,factor,sub_sub,← add_smul,mult,show t/2+a=(t+2*a)/2 by ring]

theorem thin_shift (hc : ∀ a, finrank ℂ ((letters T).eigenspace a) ≤ 1) (t : ℂ) :
    Thin (part (stable_top (letters T - (t/2) • 1))) := by
  intro a
  rw [root_shift,mult,nullity]
  have h := hc ((t+2*a)/2)
  rwa [Module.End.eigenspace_def] at h

theorem many_shift (k : Subfield ℂ)
    (hk : 2+n^2 < trSize k (Flow.entries T)+n) (t : ℂ) :
    Many (part (stable_top (letters T - (t/2) • 1))) := by
  intro a b
  have hn : ¬ support T ⊆ {t+2*a,t+2*b} := fun hs ↦
    hk.not_ge (support_small k hs)
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hn
  refine ⟨(x-t)/2,?_,?_,?_⟩
  · rw [Root,root_shift,show t+2*((x-t)/2)=x by ring]
    exact hx
  · intro h
    exact hx' (Or.inl (by linear_combination 2*h))
  intro h
  exact hx' (Or.inr (show x = t+2*b by linear_combination 2*h))

theorem sums_of_collision
    (hh : Collision (part (stable_top (letters T - (t/2) • 1)))) :
    TwoSums (support T) t := by
  obtain ⟨a,b,⟨ha,ha'⟩,⟨hb,hb'⟩,h₁,h₂⟩ := hh
  simp only [Root,root_shift] at ha ha' hb hb'
  refine ⟨t+2*a,t+2*b,ha,?_,hb,?_,?_,?_⟩
  · rwa [show 2*t-(t+2*a)=t+2*(-a) by ring]
  · rwa [show 2*t-(t+2*b)=t+2*(-b) by ring]
  · exact fun e ↦ h₁ (by linear_combination e/2)
  exact fun e ↦ h₂ (by linear_combination e/2)

theorem thin_of_weight (k : Subfield ℂ) (hn : n = 4)
    (hk : 15 ≤ trSize k (Flow.entries T)) (a : ℂ) :
    finrank ℂ ((letters T).eigenspace a) ≤ 1 := by
  have := eigenspace_cost k T a
  have hn' : n^2 = 16 := by rw [hn]; decide
  by_contra! he
  have : 4 ≤ finrank ℂ ((letters T).eigenspace a)^2 := Nat.pow_le_pow_left
    (show 2 ≤ finrank ℂ ((letters T).eigenspace a) from he) 2
  omega

variable {H : HF} (hd : lastDegree H = 2) (h : 2 ≤ lastDegree H)
include hd

theorem multiple_weight (k : Subfield ℂ) (hn : embDim H = 4) (T : Square (embDim H))
    (hk : 15 ≤ trSize k (Flow.entries T)) (t : ℂ)
    (hu : 2 ≤ finrank ℂ ((induced h T).eigenspace t)) :
    TwoSums (support T) t := by
  have hc := thin_shift (thin_of_weight k hn hk) t
  have hv : finrank ℂ (⊤ : Submodule ℂ (Vec (embDim H))) ≤ 4 := by
    rw [finrank_top,Module.finrank_pi,Fintype.card_fin,hn]
  have hn' : embDim H ^ 2 = 16 := by rw [hn]; decide
  have hs : size (letters T - (t/2) • 1) false ≤
      size (part (stable_top (letters T - (t/2) • 1))) false :=
    LinearMap.finrank_le_finrank_of_injective (top_injective _ false)
  exact sums_of_collision (two_pairs _ hc hv (many_shift k (T := T) (by omega) t)
    (hu.trans ((eigenspace_size hd T t h).trans hs)))

end FiniteHilbert.Terminal.Quadrics
