import FiniteHilbert.LongScalarModality
import FiniteHilbert.WeightProfile

/-! Realize any available rank while retaining the partition
of the roots and fixing two of the support points at zero and one. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d r s : ℕ} {u v : Vec d} {z : ℂ} {J : Finset ℕ}

open Parameters
variable {k : Subfield ℂ}

theorem anchored_set (hr : r+2 ≤ s) (ha : Available k r) :
    ∃ S : Finset ℂ, S.card = s ∧ 0 ∈ S ∧ 1 ∈ S ∧ trSize k S = r := by
  induction s, hr using Nat.le_induction with
  | base =>
    obtain ⟨u,hu⟩ := (available_tuple k r).mp ha
    have h1 : (1 : ℂ) ∉ support u := by
      intro h
      obtain ⟨i,hi⟩ := mem_support.mp h
      exact hu.transcendental i (hi.symm ▸ isAlgebraic_one)
    have h0 : (0 : ℂ) ∉ insert 1 (support u) := by
      rw [Finset.mem_insert,mem_support]
      exact fun h ↦ h.elim zero_ne_one (fun ⟨i,hi⟩ ↦ hu.ne_zero i hi)
    have he : (support u : Set ℂ) = Set.range u := by ext z; exact mem_support
    refine ⟨insert 0 (insert 1 (support u)),?_,by simp,by simp,?_⟩
    · rw [Finset.card_insert_of_notMem h0,Finset.card_insert_of_notMem h1,
        support,Finset.card_image_of_injective _ hu.injective,Finset.card_univ,Fintype.card_fin]
    rw [Finset.coe_insert,Finset.coe_insert,he,
      trSize_insert_eq k ((Set.finite_range u).insert 1) (zero_mem _),
      trSize_insert_eq k (Set.finite_range u) (one_mem _)]
    exact (tuple_rank_iff k u).mpr hu
  | succ s _ ih =>
    obtain ⟨S,hS,h0,h1,ht⟩ := ih
    have hi : (k : Set ℂ).Infinite := Set.infinite_coe_iff.mp inferInstance
    obtain ⟨z,hz,hz'⟩ := hi.exists_notMem_finset S
    refine ⟨insert z S,by rw [Finset.card_insert_of_notMem hz',hS],
      Finset.mem_insert_of_mem h0,Finset.mem_insert_of_mem h1,?_⟩
    rw [Finset.coe_insert,trSize_insert_eq k S.finite_toSet (base_le k _ hz),ht]

theorem move_support (u : Vec d) (S : Finset ℂ) (hs : distinct u = S.card) :
    ∃ v : Vec d, SameBlocks u v ∧ Set.range v = S := by
  let e : ↥(support u) ≃ ↥S := Finset.equivOfCardEq hs
  let f (i : Fin d) : ↥(support u) := ⟨u i,belongs u i⟩
  let v : Vec d := fun i ↦ (e (f i)).val
  refine ⟨v,?_,?_⟩
  · intro i j
    have h : Function.Injective (fun a ↦ (e a).val) := Subtype.val_injective.comp e.injective
    exact (show f i = f j ↔ u i = u j from Subtype.ext_iff).symm.trans h.eq_iff.symm
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact (e (f i)).property
  intro hz
  obtain ⟨a,ha⟩ := e.surjective ⟨z,hz⟩
  obtain ⟨i,hi⟩ := mem_support.mp a.property
  exact ⟨i,congrArg Subtype.val ((congrArg e (show f i = a from Subtype.ext hi)).trans ha)⟩

theorem affine_support (k : Subfield ℂ) (u : Vec d)
    (hr : r+2 ≤ distinct u) (ha : Available k r) :
    ∃ v, SameBlocks u v ∧ 0 ∈ Set.range v ∧ 1 ∈ Set.range v ∧
      trSize k (Set.range v) = r := by
  obtain ⟨S,hS,h0,h1,ht⟩ := anchored_set hr ha
  obtain ⟨v,hv,he⟩ := move_support u S hS.symm
  refine ⟨v,hv,?_⟩
  rw [he]
  exact ⟨h0,h1,ht⟩

theorem affine_rank {n e : ℕ} (hd : 2 ≤ n) (hl : n < e) (k : Subfield ℂ)
    (hu : d ≤ n-2) (u : Vec d) (hr : r+2 ≤ distinct u) (ha : Available k r) :
    ∃ v, SameBlocks u v ∧ count k (LongScalar.algebra hd hl.le v) = r := by
  obtain ⟨v,hv,h0,h1,ht⟩ := affine_support k u hr ha
  exact ⟨v,hv,(LongScalar.normalized_parameters hd hl hu k v h0 h1).2.trans ht⟩

end FiniteHilbert.BinaryForms
