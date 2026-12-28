import FiniteHilbert.PacketRational

/-! Sharp count of marked classes and a primitive scalar for every mark. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {d n k j t : ℕ} {u v : Fin d → ℂ} {z : ℂ} {i : Fin d}

open Parameters Descent
variable {L : Subfield ℂ} {B : Grid ℂ}

theorem vector_card (u : Fin d → ℂ) :
    (signals u).card = (Marked.vectors u (fun _ ↦ True)).card := by
  have h (i) : (fun j : Fin (d+1) ↦ (signal u i).coeff j) = Marked.vector u i :=
    funext (signal_coeff u i)
  apply Finset.card_bij (fun p _ (j : Fin (d+1)) ↦ p.coeff j)
  · intro p hp
    obtain ⟨i,rfl⟩ := mem_signals.mp hp
    exact Marked.mem_vectors.mpr ⟨i,trivial,(h i).symm⟩
  · intro p hp q hq he
    obtain ⟨i,rfl⟩ := mem_signals.mp hp
    obtain ⟨j,rfl⟩ := mem_signals.mp hq
    exact signal_iff.mpr ((h i).symm.trans (he.trans (h j)))
  intro x hx
  obtain ⟨i,_,rfl⟩ := Marked.mem_vectors.mp hx
  exact ⟨_,mem_signals.mpr ⟨i,rfl⟩,h i⟩

theorem packet_degree (ht : Separates u t) :
    height (packet u t) = (Marked.vectors u (fun _ ↦ True)).card := by
  rw [packet,height_pack,rootsAt_degree,(sample_eq _ _).mpr ht,vector_card]

theorem packet_adjoin (ht : Separates u t) (hb : entries (packet u t) ⊆ (L : Set ℂ))
    (i : Fin d) :
    IntermediateField.adjoin L {sample u t i} =
      IntermediateField.adjoin L (Set.range (Marked.vector u i)) := by
  apply le_antisymm <;> rw [IntermediateField.adjoin_le_iff]
  · rw [Set.singleton_subset_iff]
    exact sample_mem (L := (IntermediateField.adjoin L _).toSubfield)
      (IntermediateField.subset_adjoin _ _) t
  let E := IntermediateField.adjoin L {sample u t i}
  have he : entries (packet u t) ⊆ (E.toSubfield : Set ℂ) :=
    fun x hx ↦ E.algebraMap_mem ⟨x,hb hx⟩
  exact (sample_mem_iff ht he i).mp (IntermediateField.mem_adjoin_simple_self L _)


theorem packet_over (hb : entries (packet u t) ⊆ (L : Set ℂ)) :
    rootsAt u t ∈ Polynomial.lifts L.subtype := by
  rw [lifts_iff_coeff_lifts]
  intro i
  have hi : (rootsAt u t).coeff i ∈ L := by
    by_cases h : i ≤ (rootsAt u t).natDegree
    · apply hb
      rw [entries,Set.mem_setOf_eq,packet,pack,List.flatten_cons,List.mem_append]
      exact Or.inl (List.mem_ofFn.mpr ⟨⟨i,Nat.lt_succ_of_le h⟩,rfl⟩)
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h)]
    exact L.zero_mem
  exact ⟨⟨_,hi⟩,rfl⟩

theorem packet_extension (hd : 2 ≤ d) (k : Subfield ℂ) (ht : Separates u t)
    (hb : entries (packet u t) ⊆ (moduliField k ((relationDiagram hd).map u) : Set ℂ))
    (hz : value (packet u t) z = 0) :
    let M := moduliField k ((relationDiagram hd).map u)
    let E := IntermediateField.adjoin M {z}
    FiniteDimensional M E ∧ Module.finrank M E ≤ height (packet u t) ∧
      HasForm E ((relationDiagram hd).map u) ∧ HasForm E ((outputDiagram hd).map u) := by
  obtain ⟨i,rfl⟩ := (value_packet _ _ _).mp hz
  dsimp only
  rw [packet_adjoin ht hb i,packet_degree ht]
  exact Marked.extension hd k (P := fun _ ↦ True) (i := i) trivial

end FiniteHilbert.Moments
