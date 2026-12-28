import FiniteHilbert.TriangleCount
import FiniteHilbert.TransferForms
import FiniteHilbert.QuotientProbes

/-!
# The cost of the zero eigenvalue

The kernel of transfer through A consists of solutions descending
to V / im A. Record the upper triangle there, omitting the diagonal
for alternating solutions.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable {D : Module.End ℂ W} {R : V →ₗ[ℂ] W}
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem all_pairs {n : ℕ} (v : Fin n → V) (C : solutions A s)
    (h : ∀ p ∈ triangle n s, C.val (v p.1) (v p.2) = 0) (i j : Fin n) :
    C.val (v i) (v j) = 0 := by
  rcases lt_trichotomy i j with hij|hij|hij
  · exact h (i,j) (by cases s <;> simp [triangle,hij,hij.le])
  · subst j
    cases s
    · exact h (i,i) (by simp [triangle])
    exact vanishes C _
  rw [opposite C (v j) (v i),h (j,i) (by cases s <;> simp [triangle,hij,hij.le])]
  exact mul_zero _

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem on_cokernel (C : solutions A s) (hc : ∀ x y, C.val (A x) y = 0)
    {n : ℕ} (v : Fin n → V)
    (hv : ∀ f : Dual ℂ V, (∀ x, f (A x) = 0) → (∀ i, f (v i) = 0) → ∀ x, f x = 0)
    (h : ∀ p ∈ triangle n s, C.val (v p.1) (v p.2) = 0) : C = 0 := by
  have hz (x y) : C.val x (A y) = 0 := by rw [opposite C (A y),hc,mul_zero]
  apply solution_zero
  intro x y
  apply hv (C.val x) (hz x) _ y
  intro i
  rw [opposite C (v i)]
  rw [hv (C.val (v i)) (hz _) (all_pairs v C h i) x,mul_zero]

theorem Step.self_bound (h : Step A D R A true) (s : Bool) :
    size A s ≤ size D (!s) + (triangle (nullity A) s).card := by
  obtain ⟨F,hF⟩ := h.transfer s
  obtain ⟨v,hv⟩ := probes A
  have he : size A s ≤ size D (s ^^ true) + Fintype.card ↥(triangle (nullity A) s) := by
    apply evaluations (Y := ↥(solutions D (s ^^ true))) F
      (fun p : ↥(triangle (nullity A) s) ↦ v p.val.1) (fun p ↦ v p.val.2)
    intro C hc he
    apply on_cokernel C _ v hv (fun p hp ↦ he ⟨p,hp⟩)
    intro x y
    rw [← hF,hc]
    rfl
  simpa only [Fintype.card_coe,Bool.xor_true] using he

end FiniteHilbert.Terminal.Quadrics
