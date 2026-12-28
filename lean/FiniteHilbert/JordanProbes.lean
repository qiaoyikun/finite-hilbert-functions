import FiniteHilbert.SecondRows

/-!
# Probes for a single pair of Jordan chains
-/
noncomputable section
open Module FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Quadrics.Strings

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {P Q : Bilin V} {a b : ℂ} {x y : V}

variable {X : Type} [AddCommGroup X] [Module ℂ X]
variable {p q : X →ₗ[ℂ] Bilin V} {m n : ℕ}

def atPair (p : X →ₗ[ℂ] Bilin V) (x y : V) : Dual ℂ X where
  toFun z := p z x y
  map_add' z w := by rw [map_add]; rfl
  map_smul' r z := by rw [map_smul]; rfl

def Tests (A : Module.End ℂ V) (p q : X →ₗ[ℂ] Bilin V) (a : ℂ) (x y : V) (n : ℕ) :=
  ∃ r : ℕ → Dual ℂ X, ∀ z, (∀ k < n, r k z = 0) → y ∈ row A (p z) (q z) a x

variable (E : ∀ z, System A (p z) (q z))
include E

theorem tests_zero (hne : a+b ≠ 0) (hx : term A a x m = 0) (hy : term A b y n = 0) :
    Tests A p q a x y 0 :=
  ⟨fun _ ↦ 0,fun z _ ↦ (E z).zero_row hne hx hy⟩

theorem tests_swap (h : Tests A p q a x y n) (b : ℂ) : Tests A p q b y x n := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,fun z hz ↦ (E z).reverse_row (hr z hz) b⟩

theorem tests_diagonal (hx : term A 0 x m = 0) : Tests A p q 0 x x m := by
  refine ⟨fun i ↦ atPair p (term A 0 x i) x,fun z hz ↦ ?_⟩
  have hp : ∀ i, p z (term A 0 x i) x = 0 := by
    intro i
    rcases lt_or_ge i m with hi|hi
    · exact hz i hi
    simp [term_end hx hi]
  exact fun i ↦ ⟨hp i,(E z).diagonal hp i⟩

theorem tests_shorter (h : a+b = 0) (hl : m ≤ n)
    (hx : term A a x m = 0) (hy : term A b y n = 0) :
    Tests A p q a x y (fee ⟨a,m⟩ ⟨b,n⟩) := by
  let r : ℕ → Dual ℂ X := fun i ↦
    if i < m then atPair p (term A a x i) y else atPair q (term A a x (i-m)) y
  refine ⟨r,fun z hz ↦ ?_⟩
  simp only [fee,h,if_true,min_eq_left hl] at hz
  have hp : ∀ i, p z (term A a x i) y = 0 := by
    intro i
    rcases lt_or_ge i m with hi|hi
    · have he := hz i (by split_ifs <;> omega)
      rw [show r i = _ from if_pos hi] at he
      exact he
    simp [term_end hx hi]
  intro i
  refine ⟨hp i,?_⟩
  by_cases hi : m ≤ i
  · simp [term_end hx hi]
  by_cases he : a ≠ 0 ∧ m = n
  · by_cases hu : i+1 = n
    · apply (E z).end_zero h hp i
      rw [hu,hy,map_zero]
    have hv := hz (m+i) (by rw [if_pos he]; omega)
    simp only [r,if_neg (by omega : ¬m+i < m),Nat.add_sub_cancel_left] at hv
    exact hv
  have hv := hz (m+i) (by rw [if_neg he]; omega)
  simp only [r,if_neg (by omega : ¬m+i < m),Nat.add_sub_cancel_left] at hv
  exact hv

theorem tests_off (hx : term A a x m = 0) (hy : term A b y n = 0) :
    Tests A p q a x y (fee ⟨a,m⟩ ⟨b,n⟩) := by
  by_cases h : a+b = 0
  · rcases le_total m n with hl|hl
    · exact tests_shorter E h hl hx hy
    rw [fee_comm]
    exact tests_swap E (tests_shorter E (by rwa [add_comm] : b+a = 0) hl hy hx) a
  rw [show fee ⟨a,m⟩ ⟨b,n⟩ = 0 by simp [fee,h]]
  exact tests_zero E h hx hy

end FiniteHilbert.Terminal.Quadrics.Strings
