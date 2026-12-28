import FiniteHilbert.SpectrumRecord
import FiniteHilbert.FiniteMirrors

/-!
# How many scalars suffice to determine the letter spectrum?
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

variable {n : ℕ} {T : Square n} {a : ℂ}

def support (T : Square n) := {s | 0 < mult T s}

def Determines (S Z : Set ℂ) : Prop :=
  ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ Z, σ z = z) → ∀ x ∈ S, σ x = x

theorem entry_record (k : Subfield ℂ) {Z : Set ℂ} (hz : Z.Finite)
    (hr : (vectorTransport n).records (letters T) ⊤ Z) :
    trSize k (Flow.entries T) ≤ Z.ncard := by
  have hs : Flow.entries T ⊆ fieldOf k Z := by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    apply fixed_iff_mem.mp
    intro σ hσ
    have hb := hr σ (fun _ _ ↦ trivial) (fun z h ↦ hσ.1 z (subset_fieldOf k Z h))
      (basisVector i) Submodule.mem_top
    have hi : (vectorTransport n).act σ (basisVector i) = basisVector i := by
      funext l
      simp only [vectorTransport,Function.comp_apply,basisVector,Pi.single_apply]
      split <;> simp
    rw [hi,letters_basis] at hb
    exact congrFun hb j
  exact (trSize_le_of_subset k hz hs).trans (trSize_le k hz)

theorem support_cost (k : Subfield ℂ) {Z : Set ℂ} (hz : Z.Finite)
    (hr : Determines (support T) Z) :
    trSize k (Flow.entries T) + n ≤ Z.ncard + n^2 := by
  have hm : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ Z, σ z = z) → ∀ a, Root (letters T) a → σ a = a := by
    intro σ hf a ha
    have ht : 2*a ∈ support T := by
      change 0 < mult T (2*a)
      rw [mult,show 2*a/2=a by ring]
      exact ha
    have he := hr σ hf _ ht
    rw [map_mul,map_ofNat] at he
    exact mul_left_cancel₀ two_ne_zero he
  obtain ⟨Y,hy,_,hh,hs⟩ := fixed_spectrum (vectorTransport n) (stable_top (letters T)) hz hm
  rw [finrank_top,Module.finrank_pi,Fintype.card_fin] at hs
  exact (Nat.add_le_add_right (entry_record k hy hh) _).trans hs

theorem support_small (k : Subfield ℂ) {x y : ℂ} (hs : support T ⊆ {x,y}) :
    trSize k (Flow.entries T) + n ≤ 2 + n^2 := by
  have hb := support_cost k ((Set.finite_singleton y).insert x)
    (show Determines (support T) {x,y} from fun _ hf a ha ↦ hf a (hs ha))
  have : ({x,y} : Set ℂ).ncard ≤ 2 := (Set.ncard_insert_le x {y}).trans (by simp)
  omega

end FiniteHilbert.Terminal.Quadrics
