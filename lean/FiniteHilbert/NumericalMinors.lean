import FiniteHilbert.MinorMinimum
import FiniteHilbert.ProfileRootTest
import FiniteHilbert.MinorFixedOutput

/-! Common orders at the roots of one pencil suffice in the regular chart. -/
noncomputable section
open HilbertModality Module FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.Segre
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

def OrderData (A B : Projection n 2) (S : Finset ℂ) : Prop :=
  ∀ t ∈ S, ∀ k ≤ n, n ≤ 2*k → commonOrder t (system A k) = commonOrder t (system B k)

theorem OrderData.minimum {S : Finset ℂ} (he : OrderData A B S) (t : ℂ) (ht : t ∈ S)
    (j : ℕ) : upperMinimum A t j = upperMinimum B t j := by
  unfold upperMinimum
  refine iInf_congr fun k ↦ iInf_congr fun hk ↦ iInf_congr fun hn ↦ ?_
  rw [he t ht k hk hn]

theorem systems_of_fixed {f : Vec n ≃ₗ[ℂ] Vec n}
    (hf : ∀ x y, tensor A x y = tensor B (f x) (f y)) (k : ℕ) : system A k = system B k := by
  have hh := maps_of_transport (P := A) (Q := B) (w := LinearEquiv.refl ℂ _)
    (u := f) (v := f) hf k
  change (system A k).map LinearMap.id = system B k at hh
  rwa [Submodule.map_id] at hh

theorem orders_iff {L : Segre.Blocks ℂ}
    (h : Regular (tensor A) first) (g : Regular (tensor B) first) (hl : Records (op h) L) :
    OrderData A B (rootsOf L) ↔
      ∃ f : Vec n ≃ₗ[ℂ] Vec n, ∀ x y, tensor A x y = tensor B (f x) (f y) := by
  constructor
  · intro he
    obtain ⟨M,hm⟩ := record (op g)
    apply congruent_of_similar h g
    apply hl.similar_on_roots hm
    intro t ht j hj _
    apply ENat.coe_inj.mp
    rw [minimum_formula h t hj,minimum_formula g t hj,he.minimum t ht j]
  rintro ⟨f,hf⟩ t _ k _ _
  exact congrArg (commonOrder t) (systems_of_fixed hf k)

theorem OrderData.systems {L : Segre.Blocks ℂ}
    (h : Regular (tensor A) first) (g : Regular (tensor B) first) (hl : Records (op h) L)
    (he : OrderData A B (rootsOf L)) (k : ℕ) : system A k = system B k := by
  obtain ⟨f,hf⟩ := (orders_iff h g hl).mp he
  exact systems_of_fixed hf k

end FiniteHilbert.SymSq.Minors
