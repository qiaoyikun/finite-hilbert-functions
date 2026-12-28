import FiniteHilbert.FibreScalar
import FiniteHilbert.AffineSizes
import FiniteHilbert.InvariantFibers

/-!
# Selecting a separating form on each finite fibre

The test for a collision is a projection of a constructible set.
The least successful integer is therefore constant on each member
of a finite constructible partition of the base.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters
namespace FiniteHilbert.Codes

variable {ι κ : Type} [Fintype ι] [Fintype κ] {R : Fibers.Relation ι κ}
  {k : Subfield ℂ} {σ : ℂ ≃+* ℂ}

theorem injOn_def (hr : ConstructibleSet (Fibers.graph R)) (a : ℕ) :
    ConstructibleSet {x | Set.InjOn (linear a) (R x)} := by
  let I := ι ⊕ (κ ⊕ κ)
  let x (z : I → ℂ) := z ∘ Sum.inl
  let y (z : I → ℂ) (j : κ) := z (.inr (.inl j))
  let w (z : I → ℂ) (j : κ) := z (.inr (.inr j))
  have hx (i) : PolyOn id (fun z ↦ x z i) := PolyOn.coord id _
  have hy (i) : PolyOn id (fun z ↦ y z i) := PolyOn.coord id _
  have hw (i) : PolyOn id (fun z ↦ w z i) := PolyOn.coord id _
  have h₁ := Uniform.pull hr x y hx hy
  have h₂ := Uniform.pull hr x w hx hw
  have h₃ := constructible_eq (linear_poly hy a) (linear_poly hw a)
  have h₄ := (Uniform.pull (Uniform.diagonal κ) y w hy hw).compl
  have hp := (h₁.inter (h₂.inter (h₃.inter h₄))).project
  convert hp.compl using 1
  ext u
  constructor
  · intro h
    rintro ⟨v,hy',hw',he,hne⟩
    exact hne (h hy' hw' he).symm
  intro h b hb c hc he
  by_contra hn
  exact h ⟨Sum.elim b c,hb,hc,he,Ne.symm hn⟩

theorem first_def (hr : ConstructibleSet (Fibers.graph R)) (hf : ∀ x, (R x).Finite)
    (a : ℕ) : ConstructibleSet {x | first (hf x) = a} := by
  convert (injOn_def hr a).inter (constructible_iInter
    (fun b : Fin a ↦ (injOn_def hr b.val).compl)) using 1
  ext x
  simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff,first_iff]

theorem first_uniform (hr : ConstructibleSet (Fibers.graph R)) (hf : ∀ x, (R x).Finite) :
    ∃ B : ℕ, ∀ x, first (hf x) ≤ B := by
  obtain ⟨N,hN⟩ := Uniform.finite_bound hr hf
  exact ⟨N^2 * (Fintype.card κ - 1),fun x ↦
    (first_bound (hf x)).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hN x) 2))⟩

omit [Fintype ι] [Fintype κ] in
theorem conjugate_mem (hs : Stable k ∅ (Fibers.graph R))
    (hσ : Fixes k ∅ σ) (x : ι → ℂ) (y : κ → ℂ) (hy : y ∈ R x) :
    σ ∘ y ∈ R (σ ∘ x) :=
  hs σ hσ (Sum.elim x y) hy

omit [Fintype ι] in
theorem first_conjugate (hs : Stable k ∅ (Fibers.graph R)) (hf : ∀ x, (R x).Finite)
    (hσ : Fixes k ∅ σ) (x : ι → ℂ) : first (hf (σ ∘ x)) = first (hf x) := by
  apply le_antisymm
  · apply first_mono _ _ σ.symm
    intro y hy
    have he := conjugate_mem hs hσ.symm _ _ hy
    rwa [show σ.symm ∘ σ ∘ x = x by funext i; simp] at he
  exact first_mono _ _ σ (conjugate_mem hs hσ x)

end FiniteHilbert.Codes
