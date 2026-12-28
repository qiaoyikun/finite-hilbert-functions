import FiniteHilbert.JointClear

/-! A point of the graph over the special orbit lies in the joint closure. -/
noncomputable section
open HilbertModality Module MvPolynomial Equiv
open FiniteHilbert.BinaryForms FiniteHilbert.BinaryForms.Relative
open FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Collision

variable {n q : ℕ} {A B : Projection n q} {x y : Classes [1,n,q]}

theorem graph_limit (h : y ≤ x) (hb : law B ∈ orbit y)
    {m : ℕ} {S : Set (Law (n+q) × Vec m)}
    {F : Law (n+q) → Vec m} {D : Law (n+q) → ℂ}
    (hf : ∀ i, PolyOn lawCoordinates (fun z ↦ F z i)) (hd : PolyOn lawCoordinates D)
    (hn : D (law B) ≠ 0)
    (hs : ∀ C : Projection n q, law C ∈ orbit x → D (law C) ≠ 0 →
      (law C,fun i ↦ F (law C) i / D (law C)) ∈ S) :
    JointLimit S (law B) (fun i ↦ F (law B) i / D (law B)) := by
  intro p hp
  obtain ⟨k,hk⟩ := clear_joint hf hd p
  have he := class_test h hb (hk.mul hd) (by
    intro C ha
    by_cases ht : D (law C) = 0
    · rw [ht,mul_zero]
    have hu : atPoint (law C) (fun i ↦ F (law C) i / D (law C)) p = 0 :=
      hp _ _ (hs C ha ht)
    rw [hu,zero_mul,zero_mul])
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn)).resolve_right
    (pow_ne_zero _ hn)

end FiniteHilbert.Segre.Collision
