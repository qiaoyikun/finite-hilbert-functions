import FiniteHilbert.ScalarPermutations

/-!
# All allowed label permutations fix all attained neighbourhoods
-/
noncomputable section
open HilbertModality
namespace FiniteHilbert.LongScalar.Exact
open scoped Classical
open BinaryForms hiding bottom
open BinaryForms.Marked Projection
open Parameters Descent

variable {n e f r i j l : ℕ} {k K : Subfield ℂ} {J : Finset ℕ} {js : List ℕ}
variable (he : n+2 < e) (hf : n+2 < f) {x y : vertices k n e}
variable {p : Equiv.Perm ℕ}
open Presentation
variable {I : Finset ℕ}


theorem small_cell (hn : n ≤ 2) (hx : x ∈ cell he k J) : J = {1,2} := by
  obtain ⟨hv,u,hu,hj,_⟩ := hx
  have hb := (degree_le hv).trans hn
  have hd := distinct_le u
  have hd' : degree J = 2 := by omega
  have h1 : 1 ∈ J := by
    have hi : Fin (degree J) := ⟨0,by omega⟩
    have hm : mult u hi = 1 := by
      have := mult_pos u hi
      have := mult_lt (Common.two_iff.mp hu) hi
      omega
    exact hj ▸ mem_exponents.mpr (.inr ⟨hi,hm⟩)
  have h2 : 2 ∈ J := by
    have : degree J ∈ exponents u := mem_exponents.mpr (.inl rfl)
    rwa [hj,hd'] at this
  ext i
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hi
    obtain ⟨ha,hb'⟩ := hv _ hi
    omega
  rintro (rfl|rfl) <;> assumption

theorem small_subsingleton (hn : n ≤ 2) (k : Subfield ℂ) (J : Finset ℕ) :
    Subsingleton ↥(cell he k J) := by
  refine ⟨fun x y ↦ Subtype.ext ?_⟩
  have hv : Valid n 1 ∧ Valid n 2 := by
    have h := x.property.1
    rw [small_cell he hn x.property] at h
    exact ⟨h 1 (by simp),h 2 (by simp)⟩
  have hx : (cell he k J).Subsingleton := by
    rw [small_cell he hn x.property,← Set.encard_le_one_iff_subsingleton,
      (pair_one he k hv.1 hv.2 (by decide)).mpr rfl]
  exact hx x.property y.property

theorem fixed_image (hp : Allowed n p) (hx : x ∈ cell he k J) : J.image p = J := by
  rcases hp with rfl|⟨rfl,rfl⟩
  · simp
  rw [small_cell he le_rfl hx]
  simp [Finset.pair_comm]

theorem fixed_cell (hp : Allowed n p) (k : Subfield ℂ) (J : Finset ℕ) :
    cell he k (J.image p) = cell he k J := by
  ext x
  constructor
  · intro hx
    have hh := fixed_image he hp hx
    rwa [← Finset.image_injective p.injective hh]
  intro hx
  rwa [fixed_image he hp hx]

end FiniteHilbert.LongScalar.Exact
