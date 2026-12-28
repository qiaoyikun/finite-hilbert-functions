import FiniteHilbert.PlaneLevels
import FiniteHilbert.OptimalDepth
import FiniteHilbert.LevelTests

/-! The sharp test criterion for arbitrary subsets, down to depth two. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal FiniteHilbert.Diagrams
namespace FiniteHilbert.TernaryCubic

open Vertex
variable {H : HF} (P : Panel H) {S : Set (Classes H)} {n : ℕ}

include P

theorem Panel.force_node (ht : Tests S n) (hn : 2 ≤ n) : P.labels node ∈ S := by
  have hh : (topLevel H)ᶜ ⊆ S := P.terminal.fill_lower P.one ht (P.width hn)
  have hs : P.labels secant ∈ S :=
    hh (by simp [P.is_top,rank])
  have hm (x : Classes H) (hx : orbitDimension x = 7 + offset H) : ∃ y, x < y := by
    obtain ⟨v,rfl⟩ := P.labels.surjective x
    rw [P.orbit,add_left_inj] at hx
    have he : Edge node v := by
      cases v <;> simp_all only [rank,edge_list,node,Vertex.regular.injEq] <;> simp_all
    exact ⟨P.labels node,(P.covers.mpr he).1⟩
  obtain ⟨y,hy,he⟩ := ht.above hn hm hs (P.orbit secant)
  obtain ⟨v,rfl⟩ := P.labels.surjective y
  rw [P.labels.lt_iff_lt,strict_iff] at he
  have hv : v = node := by
    cases v <;> simp [level,Vertex.key,nodal,node] at he ⊢
    exact he.symm
  rwa [← hv]

theorem Panel.tests_iff (hf : S.Finite) (hn : 2 ≤ n) :
    Tests S n ↔ P.labels '' (singularSet : Set Vertex) ⊆ S ∧ n + 7 ≤ S.ncard := by
  have hmin : Shape.minimum H n = n + 7 := by
    rw [Shape.minimum,Shape.demand,P.count,P.single,Set.ncard_singleton,if_neg one_ne_zero]
    omega
  rw [← P.eight,← hmin]
  by_cases h3 : 3 ≤ n
  · exact P.terminal.depth_iff P.one hf (P.width hn)
      (by rw [P.single,Set.ncard_singleton]; exact h3)
  refine ⟨fun ht ↦ ?_,fun ⟨hs,hl⟩ ↦ Shape.sufficient hs hf hl⟩
  have he : (Shape.regular H)ᶜ ⊆ S := by
    intro x hx
    by_cases hx' : x ∈ topLevel H
    · have htop : x ∈ Shape.exceptionalTop H := ⟨hx',hx⟩
      rw [P.single,Set.mem_singleton_iff] at htop
      exact htop.symm ▸ P.force_node ht hn
    exact P.terminal.fill_lower P.one ht (P.width hn) hx'
  obtain ⟨x,hx,hr⟩ := P.terminal.ordinary_exists P.one ht
    (by rw [P.single,Set.ncard_singleton]; omega)
  have hp : 0 < (S ∩ Shape.regular H).ncard :=
    (Set.ncard_pos (hf.inter_of_left _)).mpr ⟨x,hx,hr⟩
  refine ⟨he,?_⟩
  rw [← Shape.regular_count he hf,P.count,hmin]
  omega

end FiniteHilbert.TernaryCubic
