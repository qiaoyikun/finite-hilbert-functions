import FiniteHilbert.MinorRootSet

/-! A common chart, and a test entirely in terms of roots of the first determinant. -/
noncomputable section
open HilbertModality Module FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.Segre
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

def RootTest (A B : Projection n 2) : Prop :=
  ∀ t : ℂ, determinant A (point t (-1)) = 0 → ∀ k ≤ n, n ≤ 2*k →
    commonOrder t (system A k) = commonOrder t (system B k)

theorem root_iff (h : Regular (tensor A) first) (g : Regular (tensor B) first) :
    RootTest A B ↔ ∃ f : Vec n ≃ₗ[ℂ] Vec n, ∀ x y, tensor A x y = tensor B (f x) (f y) := by
  obtain ⟨L,hl⟩ := record (op h)
  rw [← orders_iff h g hl]
  simp only [RootTest,OrderData,det_root h hl]

theorem root_systems (h : Regular (tensor A) first) (g : Regular (tensor B) first) :
    RootTest A B ↔ ∀ k, system A k = system B k := by
  constructor
  · intro he
    obtain ⟨f,hf⟩ := (root_iff h g).mp he
    exact systems_of_fixed hf
  intro he t _ k _ _
  rw [he k]

end FiniteHilbert.SymSq.Minors
