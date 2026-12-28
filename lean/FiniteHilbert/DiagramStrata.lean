import FiniteHilbert.DiagramFamily
import FiniteHilbert.FiniteExtension

/-!
# Partition by diagram type

The strata are the actual equivalence classes for labelled
isomorphism. All of them admit algebraic parameter tuples.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters
namespace FiniteHilbert.Diagrams.Family

variable {ι J : Type} {k : Subfield ℂ} {H : HF} (F : Family k ι J H)

theorem self_mem (u : ι → ℂ) : u ∈ F.stratum u := ⟨Labelled.refl _⟩

theorem stratum_eq {u v : ι → ℂ} :
    F.stratum u = F.stratum v ↔ Nonempty (Labelled (F.parts u) (F.parts v)) := by
  refine ⟨fun h ↦ show v ∈ F.stratum u from h.symm ▸ F.self_mem v,?_⟩
  rintro ⟨e⟩
  ext w
  exact ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩,fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

theorem partition (u : ι → ℂ) : ∃! S ∈ Set.range F.stratum, u ∈ S := by
  refine ⟨F.stratum u,⟨Set.mem_range_self _,F.self_mem u⟩,?_⟩
  rintro _ ⟨⟨v,rfl⟩,h⟩
  exact F.stratum_eq.mpr h

variable [Fintype ι] [Finite J]

theorem finite_strata : (Set.range F.stratum).Finite := by
  obtain ⟨N,hN⟩ := F.bounded
  let cell (n : Fin (N+1)) (c : LabelCode H J n.val) :=
    {v | (F.vertices v).ncard = n.val ∧ ∃ y, labelCode (F.parts v) y = c}
  have hf (n : Fin (N+1)) : (Set.range (cell n)).Finite := by
    letI := finite_codes H (Fin n.val)
    exact Set.finite_range _
  apply (Set.finite_iUnion hf).subset
  rintro _ ⟨u,rfl⟩
  letI := (F.finite_vertices u).fintype
  let n : Fin (N+1) := ⟨_,Nat.lt_succ_of_le (hN u)⟩
  let x : Fin n.val ≃ F.vertices u :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := F.vertices u)).symm).symm
  refine Set.mem_iUnion.mpr ⟨n,labelCode (F.parts u) (fun i ↦ (x i).val),?_⟩
  ext v
  exact (labelled_iff x (F.finite_vertices v)).symm

theorem algebraic (u : ι → ℂ) :
    ∃ v : ι → ℂ, (∀ i, IsAlgebraic k (v i)) ∧ Nonempty (Labelled (F.parts u) (F.parts v)) := by
  have h := F.defined_stratum u
  obtain ⟨v,hv,ha⟩ := h.stable.algebraic_point h.constructible ⟨u,F.self_mem u⟩
  exact ⟨v,fun i ↦ (mem_algebraic_iff k).mp (ha (Set.mem_range_self i)),hv⟩

theorem generic :
    ∃ w : ι → ℕ, (∀ i, 0 < w i) ∧
      Generically k (fun v ↦ Nonempty (Labelled (F.parts (fun i ↦ (w i : ℂ))) (F.parts v))) := by
  letI := F.finite_strata.fintype
  have ha (S : Set.range F.stratum) : DefinedOver k S.val := by
    obtain ⟨u,h⟩ := S.property
    rw [← h]
    exact F.defined_stratum u
  obtain ⟨⟨S,u,hu⟩,hg⟩ := DefinedOver.generic_member ha
    (fun v ↦ ⟨Set.rangeFactorization F.stratum v,F.self_mem v⟩)
  subst S
  change Generically k (fun v ↦ v ∈ F.stratum u) at hg
  obtain ⟨w,hw,he⟩ := hg.integral
  rw [F.stratum_eq.mpr he] at hg
  exact ⟨w,hw,hg⟩

end FiniteHilbert.Diagrams.Family
