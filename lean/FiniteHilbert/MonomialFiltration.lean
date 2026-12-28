import FiniteHilbert.MonomialFrame

/-!
# The weight limit preserves the entire radical filtration

The surviving basis words of length at least t+1 span the t-th space
in powerFromOne, for the original table and for its diagonal limit.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Monomial.Alphabet

variable {n d e : ℕ} {β γ : Law d} (A : Alphabet n e β)

def depth (i : Fin d) := (A.word i).card - 1

theorem factor {k : Fin d} (hk : 1 ≤ A.depth k) :
    ∃ i j, A.word i + A.word j = A.word k ∧ A.depth j + 1 = A.depth k := by
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero (A.positive (A.word_standard k))
  obtain ⟨v,hv⟩ := Multiset.exists_cons_of_mem hx
  rw [← Multiset.singleton_add] at hv
  rw [depth,hv,Multiset.card_add,Multiset.card_singleton] at hk
  have hn : v ≠ 0 := Multiset.card_pos.mp (by omega)
  have hst : A.standard ({x}+v) := hv ▸ A.word_standard k
  have h₂ := A.divisor (Multiset.singleton_ne_zero _) hn hst
  rw [add_comm] at hst
  have h₁ := A.divisor hn (Multiset.singleton_ne_zero _) hst
  obtain ⟨i,hi⟩ := (A.word_iff _).mp h₁
  obtain ⟨j,hj⟩ := (A.word_iff _).mp h₂
  refine ⟨i,j,by rw [hi,hj,hv],?_⟩
  rw [depth,depth,hj,hv,Multiset.card_add,Multiset.card_singleton]
  omega

theorem powers (hp : ∀ i j k, A.word i + A.word j = A.word k →
      γ (basisVector i) (basisVector j) = basisVector k)
    (hs : ∀ i j k, lawCoordinates γ (i,j,k) ≠ 0 →
      (A.word i).card + (A.word j).card ≤ (A.word k).card) (t : ℕ) :
    powerFromOne γ t = Words.layer (Pi.basisFun ℂ (Fin d)) A.depth t := by
  let B := Pi.basisFun ℂ (Fin d)
  have hb (i) : B i = basisVector i := Pi.basisFun_apply _ _ _
  apply Words.powers B
  · intro i j
    rw [hb,hb,← B.sum_repr (γ (basisVector i) (basisVector j))]
    apply Submodule.sum_mem
    intro k _
    have hcoord : B.repr (γ (basisVector i) (basisVector j)) k =
        lawCoordinates γ (i,j,k) := Pi.basisFun_repr _ _ _ _
    rw [hcoord]
    by_cases h : lawCoordinates γ (i,j,k) = 0
    · rw [h,zero_smul]; exact zero_mem _
    apply Submodule.smul_mem
    apply Words.word_mem
    have := hs i j k h
    have := A.word_pos i
    have := A.word_pos j
    unfold depth
    omega
  intro k m hk
  rw [hb]
  induction m generalizing k with
  | zero => rw [powerFromOne]; exact Submodule.mem_top
  | succ m ih =>
    obtain ⟨i,j,he,hj⟩ := A.factor (show 1 ≤ A.depth k by omega)
    rw [powerFromOne]
    exact Submodule.subset_span ⟨_,_,ih j (by omega),(hp i j k he).symm⟩

theorem same_powers (t : ℕ) : powerFromOne A.limit t = powerFromOne A.source t := by
  have h (i j k) (hk : lawCoordinates A.limit (i,j,k) ≠ 0) :
      (A.word i).card + (A.word j).card ≤ (A.word k).card := by
    have he : A.word i + A.word j = A.word k := by
      by_contra hn
      exact hk (by rw [A.limit_coord,if_neg hn])
    rw [← Multiset.card_add,he]
  exact (A.powers (fun _ _ _ ↦ A.limit_product) h t).trans
    (A.powers (fun _ _ _ ↦ A.source_product) (fun _ _ _ ↦ A.degree_step) t).symm

theorem limit_mem {H : HF} {α : Law (radicalDim H)}
    (B : Alphabet n e α) (ha : α ∈ X H) : B.limit ∈ X H := by
  have hb := lawOrbit_subset_X ha B.source_mem
  refine ⟨ha.1,?_,?_,(B.same_powers _).trans hb.2.2.2.1,fun t ht ↦ ?_⟩
  · have hh := B.specializes.preserve (HilbertModality.LawSpace.algebraic_comm _) fun z hz ↦ by
      rw [Set.mem_setOf_eq,lawOfCoordinates_lawCoordinates]
      exact (lawOrbit_subset_X ha hz).2.1
    rwa [Set.mem_setOf_eq,lawOfCoordinates_lawCoordinates] at hh
  · have hh := B.specializes.preserve (HilbertModality.LawSpace.algebraic_assoc _) fun z hz ↦ by
      rw [Set.mem_setOf_eq,lawOfCoordinates_lawCoordinates]
      exact (lawOrbit_subset_X ha hz).2.2.1
    rwa [Set.mem_setOf_eq,lawOfCoordinates_lawCoordinates] at hh
  rw [B.same_powers]
  exact hb.2.2.2.2 t ht

end FiniteHilbert.Monomial.Alphabet
