import FiniteHilbert.MixedMinorTest
import FiniteHilbert.LocalQueryCount

/-! Read exactly the indicated finite set of scalar entries. -/
noncomputable section
open HilbertModality Module Polynomial FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.PencilIndex
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

open FiniteHilbert.Segre
open scoped ENat

def entryAt (h : Regular (tensor A) first) (mode : ℂ → Bool) (t : ℂ) (j : ℕ) : ℕ :=
  if mode t then finrank ℂ (LinearMap.ker (shift (op h) t ^ j)) else orderAt A t (n-j)

def SameTable (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (mode : ℂ → Bool) (S : Finset ℂ) : Prop :=
  (∀ t ∈ S, orderAt A t n = orderAt B t n) ∧
  ∀ x ∈ queries A S, entryAt h mode x.1 x.2 = entryAt g mode x.1 x.2

theorem table_mixed (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (mode : ℂ → Bool) {S : Finset ℂ} (hs : ∀ t, t ∈ S ↔ determinant A (point t (-1)) = 0) :
    SameTable h g mode S ↔ MixedTest h g mode := by
  constructor
  · rintro ⟨ht,he⟩ t hr
    have hu := (hs t).mpr hr
    have hv (j : ℕ) (hj : 1 ≤ j) (hb : 2*j ≤ orderAt A t n) :=
      he ⟨t,j⟩ (query_mem.mpr ⟨hu,hj,hb⟩)
    refine ⟨ht t hu,?_⟩
    split <;> rename_i hc <;> simpa only [entryAt,hc,if_true,if_false] using hv
  intro he
  refine ⟨fun t ht ↦ (he t ((hs t).mp ht)).1,?_⟩
  rintro ⟨t,j⟩ hj
  obtain ⟨ht,hj,hb⟩ := query_mem.mp hj
  have hu := (he t ((hs t).mp ht)).2
  split at hu <;> rename_i hc <;>
    simpa only [entryAt,hc,if_true,if_false] using hu j hj hb

theorem table_congruence (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (mode : ℂ → Bool) {S : Finset ℂ} (hs : ∀ t, t ∈ S ↔ determinant A (point t (-1)) = 0) :
    SameTable h g mode S ↔
      ∃ f : Vec n ≃ₗ[ℂ] Vec n, ∀ x y, tensor A x y = tensor B (f x) (f y) :=
  (table_mixed h g mode hs).trans (mixed_congruence h g mode)

end FiniteHilbert.SymSq.Minors
