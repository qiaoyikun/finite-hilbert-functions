import FiniteHilbert.MinorForms

/-! It suffices to store one order for each set of k rows or columns. -/
noncomputable section
open HilbertModality Module Matrix
namespace FiniteHilbert.SymSq.Minors

variable {n q k : ℕ}
variable {r : ℕ} {J : Fin r → Fin k → Fin n}

/-- Each injective tuple has a reordering in the list. -/
def Complete (J : Fin r → Fin k → Fin n) : Prop :=
  ∀ i : Fin k → Fin n, Function.Injective i → ∃ a, ∀ j, ∃ b, i j = J a b

theorem Complete.perm (h : Complete J) {i : Fin k → Fin n} (hi : Function.Injective i) :
    ∃ a, ∃ σ : Equiv.Perm (Fin k), i = J a ∘ σ := by
  obtain ⟨a,ha⟩ := h i hi
  choose f hf using ha
  have hfi : Function.Injective f := by
    intro x y hxy
    exact hi (by rw [hf x,hf y,hxy])
  exact ⟨a,Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi),funext hf⟩

theorem Complete.test (h : Complete J) {S : Submodule ℂ (Forms q)}
    {A : Projection n q} {Y : Fin k → Vec n}
    (hs : ∀ a, minor A (basisVector ∘ J a) Y ∈ S) (X : Fin k → Vec n) :
    minor A X Y ∈ S := by
  apply of_basis
  intro i hi
  obtain ⟨a,σ,rfl⟩ := h.perm hi
  let f := S.mkQ.compAlternatingMap (rows A Y)
  have hz : f (basisVector ∘ J a) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr (hs a)
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change f ((basisVector ∘ J a) ∘ σ) = 0
  rw [f.map_perm,hz,smul_zero]

def coord (A : Projection n q) (J : Fin r → Fin k → Fin n) (p : Fin r × Fin r) :=
  minor A (basisVector ∘ J p.1) (basisVector ∘ J p.2)

theorem Complete.span (h : Complete J) (A : Projection n q) :
    system A k = Submodule.span ℂ (Set.range (coord A J)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨X,Y⟩,rfl⟩
    apply h.test (Y := Y) (A := A)
    intro a
    rw [minor_symm]
    apply h.test
    intro b
    exact Submodule.subset_span ⟨(b,a),rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,b⟩,rfl⟩
  exact mem A _ _

end FiniteHilbert.SymSq.Minors
