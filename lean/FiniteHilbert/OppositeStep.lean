import FiniteHilbert.PairedFactor
import FiniteHilbert.TransferForms
import FiniteHilbert.QuotientProbes

/-!
# A rectangular array for two opposite factors

If C is killed by (A+a)(A-a), the values C((A+a)x,y) factor
through V / im(A-a) and V / im(A+a). They determine C when a ≠ 0.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable {D : Module.End ℂ W} {R : V →ₗ[ℂ] W}
variable {a : ℂ}

theorem opposite_zero (ha : a ≠ 0) (C : solutions A s)
    (hc : ∀ x y, C.val (paired A a x) y = 0)
    {m n : ℕ} (v : Fin m → V) (w : Fin n → V)
    (hv : ∀ f : Dual ℂ V, (∀ x, f (factor A a x) = 0) → (∀ i, f (v i) = 0) → ∀ x, f x = 0)
    (hw : ∀ f : Dual ℂ V, (∀ x, f (factor A (-a) x) = 0) → (∀ i, f (w i) = 0) → ∀ x, f x = 0)
    (h : ∀ i j, C.val (factor A (-a) (v i)) (w j) = 0) : C = 0 := by
  apply kills ha
  intro x y
  apply hv ((C.val.flip y).comp (factor A (-a))) (fun x ↦ hc x y) _ x
  intro i
  apply hw (C.val (factor A (-a) (v i))) _ (h i) y
  intro z
  rw [factor_unmove,paired_eq,← paired_move,hc,neg_zero]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem Step.pair_bound (h : Step A D R (paired A a) false) (ha : a ≠ 0) (s : Bool) :
    size A s ≤ size D s + nullity (factor A a) * nullity (factor A (-a)) := by
  obtain ⟨F,hF⟩ := h.transfer s
  obtain ⟨v,hv⟩ := probes (factor A a)
  obtain ⟨w,hw⟩ := probes (factor A (-a))
  let ι := Fin (nullity (factor A a)) × Fin (nullity (factor A (-a)))
  have he : size A s ≤ size D (s ^^ false) + Fintype.card ι := by
    apply evaluations (Y := ↥(solutions D (s ^^ false))) F
      (fun p : ι ↦ factor A (-a) (v p.1)) (fun p ↦ w p.2)
    intro C hc he
    apply opposite_zero ha C _ v w hv hw (fun i j ↦ he (i,j))
    intro x y
    rw [← hF,hc]
    rfl
  simpa only [ι,Fintype.card_prod,Fintype.card_fin,Bool.xor_false] using he

end FiniteHilbert.Terminal.Quadrics
