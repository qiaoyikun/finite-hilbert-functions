import FiniteHilbert.PinnedBudget

/-!
# A matrix parameter bound with a shared record of the spectrum
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U : Submodule ℂ V} {a b : ℂ}

variable {ι : Type} [Fintype ι] (C : Transport V ι)

theorem ambient_pinned (A : Module.End ℂ V) {Z : Set ℂ} (S : Finset ℂ) (c : ℂ)
    (hf : Z.Finite) (hz : ∀ a, Root A a → pinned Z a) :
    ∃ Y : Set ℂ, Y.Finite ∧ Z ⊆ Y ∧ C.records A ⊤ Y ∧
      Y.ncard + 2*size A false + loss S (spectrumAt A c) c ≤
        Z.ncard + (finrank ℂ V)^2 + nullity A := by
  obtain ⟨Y,hy,hs,hr,hb⟩ := pinned_budget C Z S c (stable_top A) false hf hz
  refine ⟨Y,hy,hs,hr,?_⟩
  have hu : size A false ≤ size (part (stable_top A)) false :=
    LinearMap.finrank_le_finrank_of_injective (top_injective A false)
  have he : spectrumAt (part (stable_top A)) c = spectrumAt A c := by
    funext x
    rw [spectrumAt,spectrumAt,shifted_nullity,top_inf_eq]
    rfl
  rw [he,restricted_nullity,top_inf_eq,finrank_top,if_neg Bool.false_ne_true] at hb
  unfold nullity
  omega

variable {n : ℕ} {T : Square n}

theorem pinned_entries (k : Subfield ℂ) {Z : Set ℂ} (hz : Z.Finite) (hp : pinned Z a)
    (hr : (vectorTransport n).records (letters T - a • 1) ⊤ Z) :
    trSize k (Flow.entries T) ≤ Z.ncard := by
  have hs : Flow.entries T ⊆ fieldOf k Z := by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    apply fixed_iff_mem.mp
    intro σ hσ
    have hf : ∀ z ∈ Z, σ z = z := fun z h ↦ hσ.1 z (subset_fieldOf k _ h)
    have he := hr σ (fun _ _ ↦ trivial) hf
    have hb := Transport.onPlane.unshift (vectorTransport n) he (hp σ hf) (basisVector i)
      Submodule.mem_top
    have hi : (vectorTransport n).act σ (basisVector i) = basisVector i := by
      funext l
      simp only [vectorTransport,Function.comp_apply,basisVector,Pi.single_apply]
      split <;> simp
    rw [hi,letters_basis] at hb
    exact congrFun hb j
  exact (trSize_le_of_subset k hz hs).trans (trSize_le k hz)

theorem pinned_shift (T : Square n) {c : ℂ} {Z : Set ℂ} (hp : c ∈ Z)
    (hz : ∀ z, 0 < mult T z → pinned Z z) (a : ℂ)
    (hr : Root (letters T - (c/2) • 1) a) : pinned Z a := by
  have he : 0 < mult T (c+2*a) := by
    unfold mult
    rw [← shift_plus T c,show (c+2*a-c)/2 = a by ring]
    exact hr
  intro σ hσ
  have ht := hz _ he σ hσ
  have h₂ : σ 2 = 2 := by rw [one_add_one_eq_two.symm,map_add,map_one]
  rw [map_add,map_mul,hσ c hp,h₂] at ht
  exact mul_left_cancel₀ two_ne_zero (add_left_cancel ht)

theorem pinned_cost (k : Subfield ℂ) (T : Square n) (S : Finset ℂ)
    {c : ℂ} {Z : Set ℂ} (hf : Z.Finite) (hp : c ∈ Z)
    (hz : ∀ z, 0 < mult T z → pinned Z z) :
    trSize k (Flow.entries T) + 2*size (letters T - (c/2) • 1) false + loss S (mult T) c ≤
      Z.ncard + n^2 + mult T c := by
  obtain ⟨Y,hy,hs,hr,hb⟩ := ambient_pinned (vectorTransport n) _ S c hf
    (pinned_shift T hp hz)
  have ha : pinned Y (c/2) := by
    intro σ hσ
    have h₂ : σ 2 = 2 := by rw [one_add_one_eq_two.symm,map_add,map_one]
    rw [map_div₀,hσ _ (hs hp),h₂]
  have he := pinned_entries k hy ha hr
  have hm : spectrumAt (letters T - (c/2) • 1) c = mult T := by
    funext z
    rw [spectrumAt,shift_plus]
    rfl
  rw [hm,Module.finrank_pi,Fintype.card_fin] at hb
  exact (Nat.add_le_add_right (Nat.add_le_add_right he _) _).trans hb

end FiniteHilbert.Terminal.Quadrics
