import FiniteHilbert.MinorMonomials

/-! Two ways to identify a full system or the hyperplane vanishing at infinity. -/
noncomputable section
open HilbertModality Module Polynomial
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {F : Forms 2} {p : ℂ[X]}

def initial (k m : ℕ) := Submodule.span ℂ (Set.range fun i : Fin m ↦ mon k i.val)

variable {A : Projection n 2}

theorem initial_le {m : ℕ} (h : ∀ i : Fin m, mon k i.val ∈ system A k) :
    initial k m ≤ system A k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact h i

theorem full (h : ∀ i : Fin (k+1), mon k i.val ∈ system A k) :
    system A k = initial k (k+1) := by
  refine le_antisymm ?_ (initial_le h)
  intro F hF
  obtain ⟨p,hp⟩ := chart hF
  rw [hp.expand]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨i,Finset.mem_range.mp hi⟩,rfl⟩)

theorem hyperplane (h : ∀ i : Fin k, mon k i.val ∈ system A k)
    (hz : ∀ F ∈ system A k, F (point 0 1) = 0) :
    system A k = initial k k := by
  refine le_antisymm ?_ (initial_le h)
  intro F hF
  obtain ⟨p,hp⟩ := chart hF
  rw [hp.expand,Finset.sum_range_succ,hp.infinity,hz F hF,zero_smul,add_zero]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨i,Finset.mem_range.mp hi⟩,rfl⟩)

theorem too_large (hk : n < k) (A : Projection n 2) : system A k = ⊥ := by
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨X,Y⟩,rfl⟩
  apply of_basis (Y := Y) (A := A)
  intro i hi
  exact (hk.not_ge (by simpa using Fintype.card_le_of_injective i hi)).elim

theorem empty_size (A B : Projection n 2) : system A 0 = system B 0 := by
  have h (P : Projection n 2) : system P 0 = initial 0 1 := by
    apply full
    intro i
    have he : mon 0 i.val = minor (k := 0) P (fun _ ↦ 0) (fun _ ↦ 0) := by
      funext z; fin_cases i; simp [mon,minor]
    rw [he]
    exact mem _ _ _
  rw [h A,h B]

end FiniteHilbert.SymSq.Minors
