import FiniteHilbert.MonomialField

/-! The ordered replacements that leave a given set of monomials. -/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial
namespace FiniteHilbert.Terminal.Flow

variable {n : ℕ} {i j u v : Fin n} {m : Exponent n} {D : Finset (Exponent n)}

def blocks (D : Finset (Exponent n)) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun p ↦ ∃ m ∈ D, p.1 ∈ m.support ∧ replace m p.1 p.2 ∉ D

theorem mem_blocks {p : Fin n × Fin n} : p ∈ blocks D ↔
    ∃ m ∈ D, p.1 ∈ m.support ∧ replace m p.1 p.2 ∉ D := by
  simp only [blocks,Finset.mem_filter,Finset.mem_univ,true_and]

def monomials (D : Finset (Exponent n)) : Submodule ℂ (Poly n) :=
  Submodule.span ℂ (unitMon '' (D : Set (Exponent n)))

theorem mon_mem (hm : m ∈ D) : unitMon m ∈ monomials D :=
  Submodule.subset_span (Set.mem_image_of_mem _ hm)

theorem outside {p : Poly n} (hp : p ∈ monomials D) (hm : m ∉ D) :
    MvPolynomial.coeff m p = 0 := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    have hn : a ≠ m := by rintro rfl; exact hm ha
    simp [unitMon,coeff_monomial,hn]
  | zero => simp
  | add _ _ _ _ hu hv => simp [hu,hv]
  | smul c _ _ hu => simp [hu]

theorem blocks_iff (D : Finset (Exponent n)) (T : Square n) :
    (∀ p ∈ monomials D, fieldMap n T p ∈ monomials D) ↔
      ∀ ij ∈ blocks D, T ij.1 ij.2 = 0 := by
  constructor
  · rintro h ⟨i,j⟩ hb
    obtain ⟨m,hm,hi,hj⟩ := mem_blocks.mp hb
    have hn : i ≠ j := by
      rintro rfl
      exact hj ((replace_self hi).symm ▸ hm)
    have h₀ := outside (h _ (mon_mem hm)) hj
    rw [replace_entry _ hi hn] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left
      (Nat.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  intro h p hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    rw [differentiate_monomial]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : replace a i j ∈ D
    · exact Submodule.smul_mem _ _ (mon_mem hj)
    have he : T i j = 0 := h (i,j) (mem_blocks.mpr ⟨a,ha,hi,hj⟩)
    simp only [he,mul_zero,zero_smul,Submodule.zero_mem]
  | zero => simp
  | add _ _ _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul c _ _ hu => rw [Derivation.map_smul]; exact Submodule.smul_mem _ _ hu

def readBlocks (D : Finset (Exponent n)) :
    Square n →ₗ[ℂ] (↥(blocks D) → ℂ) where
  toFun T p := T p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem readBlocks_onto (D : Finset (Exponent n)) : Function.Surjective (readBlocks D) := by
  intro x
  refine ⟨fun i j ↦ if h : (i,j) ∈ blocks D then x ⟨(i,j),h⟩ else 0,?_⟩
  funext p
  rcases p with ⟨⟨i,j⟩,h⟩
  exact dif_pos h

theorem blocks_rank (D : Finset (Exponent n)) :
    (blocks D).card + finrank ℂ (LinearMap.ker (readBlocks D)) = n^2 := by
  have he := (readBlocks D).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (readBlocks_onto D)] at he
  simpa [Square,finrank_pi_fintype,sq] using he

theorem blocks_singleton (m : Exponent n) :
    (blocks {m}).card = m.support.card * (n-1) := by
  let t := fun i : Fin n ↦ (Finset.univ.erase i).image (fun j ↦ (i,j))
  have hm : blocks {m} = m.support.biUnion t := by
    ext ⟨i,j⟩
    simp only [mem_blocks,Finset.mem_singleton,exists_eq_left,Finset.mem_biUnion,t,
      Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true,Prod.mk.injEq]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨i,h,j,fun e ↦ h' (by rw [e,replace_self h]),rfl,rfl⟩
    rintro ⟨a,ha,b,hb,rfl,rfl⟩
    exact ⟨ha,fun e ↦ (replace_smaller ha (Ne.symm hb)).ne (DFunLike.congr_fun e _)⟩
  have hd : (m.support : Set (Fin n)).PairwiseDisjoint t := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hq
    exact hij (congrArg Prod.fst he.symm)
  rw [hm,Finset.card_biUnion hd]
  have h (i : Fin n) : (t i).card = n-1 := by
    unfold t
    rw [Finset.card_image_of_injective _ (fun _ _ he ↦ congrArg Prod.snd he),
      Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
  simp [h]

end FiniteHilbert.Terminal.Flow
