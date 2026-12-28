import FiniteHilbert.RankKeyMeaning

/-! Identify the binary, ternary and dependent keys independently of the returned graph. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Calculator Compression
variable {n b m : ℕ}

theorem binary_top : IsTop (1 : Fin 2) := fun i ↦ by omega

theorem binary_roots (i : Fin 2) :
    (regularBinary i).val ∈ Determinants.stratum 2 (i.val+1) := by
  have ht : IsTop (regularBinary 1) := by
    intro x
    obtain ⟨j,rfl⟩ := regularBinary.surjective x
    exact regularBinary.le_iff_le.mpr (binary_top j)
  fin_cases i
  · obtain ⟨L,hL⟩ := (Segre.regular_iff _).mp (regularBinary 0).property
    have hne : (rootsOf L).card ≠ 2 := by
      intro h
      have he : regularBinary 0 = regularBinary 1 :=
        (simple_iff_top ht).mp ⟨L,hL,h⟩
      exact (by decide : (0 : Fin 2) ≠ 1) (regularBinary.injective he)
    have := Determinants.support_range hL
    exact ⟨L,hL,show (rootsOf L).card = 1 by omega⟩
  exact (simple_iff_top ht).mpr rfl

theorem ternary_slot (i : Fin 5) :
    (regularTernary (regularFive.enum i)).val =
    Pencils.outputDiagram (Fixed.pencils.enum (regularSlot i)) := rfl

theorem equalRankOrder_extends (hb : b ≤ n) (u : RegularClasses b) :
    Extends (List.replicate (n-b) 0) u.val (equalRankOrder hb u).val := by
  have hd : n = b + blockSize (List.replicate (n-b) 0) := by
    simp only [cost_eq,List.length_replicate,List.sum_replicate,smul_zero]
    omega
  have hn : ¬ ∃ i ∈ List.replicate (n-b) 0, 0 < i := by simp
  exact (index_order_zero hd hn).choose_spec u

def equalMeaning (n b : ℕ) : Key → Classes [1,n,2] → Prop :=
  if b = 2 then regularMeaning (List.replicate (n-b) 0) regularBinary binaryName
  else regularMeaning (List.replicate (n-b) 0) regularTernary ternaryName

theorem equal_named (hb : 2 ≤ b) (hn : b ≤ n) (hf : b ≤ 3) :
    NamedTable (rankStratum n b b) (rankTable (regularNumber b)) (equalMeaning n b) := by
  rcases (show b = 2 ∨ b = 3 by omega) with rfl|rfl
  · exact regular_named (e := regularBinary) twoListing rfl binaryName (by decide)
      (equalRankOrder hn) (equalRankOrder_extends hn)
  exact regular_named (e := regularTernary) (Listing.small regularFive (by decide)) rfl
    ternaryName (fun _ ↦ rfl) (equalRankOrder hn) (equalRankOrder_extends hn)

def scalarMeaning (n b m : ℕ) (u : Key) (x : Classes [1,n,2]) : Prop :=
  (0,Sum.inr "scalar") = u ∧ x ∈ dependentSet n (shortIndices (n-m) (m-b)) (3*b-2*m)

theorem Fits.scalar_named (h : Fits n b m) (ht : 3*b-2*m ≤ 1) :
    NamedTable (rankStratum n b m) (rankTable (rankNumber b m)) (scalarMeaning n b m) := by
  obtain ⟨x,hx⟩ := h.unique_class ht
  have h1 := (rank_card h (by omega)).symm.trans (Set.ncard_eq_one.mpr ⟨x,hx⟩)
  have hm : x ∈ indexSet n (shortIndices (n-m) (m-b)) (3*b-2*m) := by
    rw [← h.unique_list ht,hx]
    exact Set.mem_singleton _
  rw [hx,h1]
  apply named_by oneListing (OrderIso.ofUnique _ _) rfl
  intro i u
  have he : ((OrderIso.ofUnique (Fin 1) (↥({x} : Set (Classes [1,n,2])))) i).val = x :=
    Set.mem_singleton_iff.mp (Subtype.property _)
  rw [he]
  exact and_iff_left (tiny_dependent hm ht)

end FiniteHilbert.Segre.Kronecker
