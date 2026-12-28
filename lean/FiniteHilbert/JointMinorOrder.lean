import FiniteHilbert.JointLawMinor
import FiniteHilbert.JointOrderSum
import FiniteHilbert.FiniteMinorOrder

/-! Convert the common order into a condition on each specialized polynomial. -/
noncomputable section
open HilbertModality Module Equiv Polynomial
open FiniteHilbert.BinaryForms FiniteHilbert.BinaryForms.Relative
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Collision

open scoped Classical ENat
open SymSq.Minors
variable {n k : ℕ} {L M : Blocks ℂ} {u v w : Vec n} {s t : ℂ}
  {A B : Projection n 2} {x y : Classes [1,n,2]} {ι : ℂ → Fin n}

theorem order_iff (h : Regular (tensor A) first) (hk : k ≤ n) (u : Vec n) (t : ℂ) (r : ℕ) :
    r ≤ orderAt A t k ↔ ∀ I J : Fin k → Vec n,
      (Polynomial.X - Polynomial.C t)^r ∣ (variableMinor I J).map (atPoint (law A) u) := by
  rw [← ENat.coe_le_coe,coe_orderAt h t hk,le_commonOrder (polynomial_space h hk t)]
  constructor
  · intro he I J
    exact (local_line (variable_eval A u I J) t r).mp (he (Minors.mem A I J))
  intro he
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨I,J⟩,rfl⟩
  exact (local_line (variable_eval A u I J) t r).mpr (he I J)

theorem minor_sum {T : Finset ℂ} {S : Set (Law (n+2) × Vec n)}
    (h : JointLimit S (law B) w) (g : Regular (tensor B) first) (hk : k ≤ n)
    (r : ℂ → ℕ) (hw : ∀ a ∈ T, w (ι a) = t)
    (hi : ∀ b v, (b,v) ∈ S → Set.InjOn (v ∘ ι) T)
    (hp : ∀ b v, (b,v) ∈ S → ∃ A : Projection n 2, b = law A ∧ Regular (tensor A) first ∧
      ∀ a ∈ T, r a ≤ orderAt A (v (ι a)) k) :
    ∑ a ∈ T, r a ≤ orderAt B t k := by
  rw [order_iff g hk w]
  intro I J
  apply Collision.order_sum h r _ hw hi
  intro b v hv a ha
  obtain ⟨A,rfl,g',he⟩ := hp b v hv
  exact (order_iff g' hk v _ _).mp (he a ha) I J

end FiniteHilbert.Segre.Collision
