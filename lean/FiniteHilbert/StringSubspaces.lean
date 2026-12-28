import FiniteHilbert.StringPowers
import FiniteHilbert.RestrictedProducts

/-! Subspaces spanned by final segments of the two strings. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.TwoStrings

variable {e b d : ℕ} (B : Frame e b d) {L : Rule}

def after (p q : ℕ) : Idx e b → Prop
  | .inl i => p ≤ i.val
  | .inr i => q ≤ i.val

def cut (p q : ℕ) := Submodule.span ℂ (B '' {i | after p q i})

def cutEquiv (e b p q : ℕ) :
    {i : Idx e b // after p q i} ≃ Idx (e-p) (b-q) where
  toFun
    | ⟨.inl i, h⟩ => .inl ⟨i.val-p, by change p ≤ i.val at h; omega⟩
    | ⟨.inr i, h⟩ => .inr ⟨i.val-q, by change q ≤ i.val at h; omega⟩
  invFun
    | .inl i => ⟨.inl ⟨i.val+p, by omega⟩, Nat.le_add_left _ _⟩
    | .inr i => ⟨.inr ⟨i.val+q, by omega⟩, Nat.le_add_left _ _⟩
  left_inv := by
    rintro ⟨i|i,h⟩
    · exact Subtype.ext (congrArg Sum.inl (Fin.ext (Nat.sub_add_cancel h)))
    · exact Subtype.ext (congrArg Sum.inr (Fin.ext (Nat.sub_add_cancel h)))
  right_inv := by
    rintro (i|i) <;> exact congrArg _ (Fin.ext (Nat.add_sub_cancel _ _))

theorem cut_rank (p q : ℕ) : finrank ℂ (cut B p q) = (e-p)+(b-q) := by
  classical
  have he : B '' {i | after p q i} =
      Set.range (B ∘ (Subtype.val : {i : Idx e b // after p q i} → Idx e b)) := by
    ext x
    exact ⟨fun ⟨i,h,u⟩ ↦ ⟨⟨i,h⟩,u⟩, fun ⟨i,u⟩ ↦ ⟨_,i.property,u⟩⟩
  rw [cut, he, finrank_span_eq_card (B.linearIndependent.comp _ Subtype.val_injective),
    ← Nat.card_eq_fintype_card, Nat.card_congr (cutEquiv _ _ _ _), Nat.card_sum,
    Nat.card_fin, Nat.card_fin]

theorem power_cut (h : Valid e b L) (t : ℕ) : powerFromOne (law B L) t = cut B t t := by
  rw [powers B L h, cut, Words.layer]
  congr 2
  apply congrArg (Set.image B)
  ext i
  cases i <;> rfl

theorem cut_le {p q : ℕ} (L : Rule) {V : Submodule ℂ (Vec d)}
    (hp : ∀ i, p ≤ i → i < e → P B i ∈ V)
    (hy : ∀ i, q ≤ i → i < b → Y B L i ∈ V) : cut B p q ≤ V := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i|i,h,rfl⟩
  · rw [← P_fin B]
    exact hp _ h i.isLt
  · rw [← Y_fin B L]
    exact hy _ h i.isLt

theorem P_cut {p q i : ℕ} (hi : p ≤ i) : P B i ∈ cut B p q := by
  by_cases h : i < e
  · rw [P, dif_pos h]
    exact Submodule.subset_span ⟨.inl ⟨_,h⟩,hi,rfl⟩
  rw [P_zero B (le_of_not_gt h)]
  exact Submodule.zero_mem _

theorem Y_cut (ht : L.tip = 0) {p q i : ℕ} (hi : q ≤ i) : Y B L i ∈ cut B p q := by
  by_cases h : i < b
  · rw [Y, dif_pos h]
    exact Submodule.subset_span ⟨.inr ⟨_,h⟩,hi,rfl⟩
  rw [Y_end B L (le_of_not_gt h), ht, zero_smul]
  exact Submodule.zero_mem _

theorem Y_stop (ht : L.tip = 0) {i : ℕ} (hi : b ≤ i) : Y B L i = 0 := by
  rw [Y_end B L hi, ht, zero_smul]

theorem product_le {p q : ℕ} {V : Submodule ℂ (Vec d)}
    (h : Valid e b L)
    (hP : ∀ i j, p ≤ i → p ≤ j → P B (i+j+1) ∈ V)
    (hM : ∀ i j, p ≤ i → q ≤ j → Y B L (i+j+1) ∈ V)
    (hY : ∀ i j, q ≤ i → q ≤ j → square B L (i+j) ∈ V) :
    productsOf (law B L) (cut B p q) ≤ V := by
  rw [productsOf_le]
  intro x hx y hy
  suffices cut B p q ≤ V.comap ((law B L).flip y) from this hx
  refine cut_le B L ?_ ?_
  · intro i hi _
    change law B L (P B i) y ∈ V
    suffices cut B p q ≤ V.comap (law B L (P B i)) from this hy
    apply cut_le B L
    · intro j hj _
      exact Submodule.mem_comap.mpr ((pp B L i j).symm ▸ hP i j hi hj)
    · intro j hj _
      exact Submodule.mem_comap.mpr ((py B L h i j).symm ▸ hM i j hi hj)
  intro i hi _
  change law B L (Y B L i) y ∈ V
  suffices cut B p q ≤ V.comap (law B L (Y B L i)) from this hy
  apply cut_le B L
  · intro j hj _
    rw [Submodule.mem_comap, yp B L h, Nat.add_comm i j]
    exact hM j i hj hi
  · intro j hj _
    rw [Submodule.mem_comap, yy B L h]
    exact hY i j hi hj

theorem powerTest (L : Rule) (n : ℕ) : PowerTest (P B 0) n (law B L) = P B n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [PowerTest, ih, pp, Nat.zero_add]

theorem shift_kernel (h : Valid e b L) (ht : L.tip = 0) {n : ℕ} (hn : b ≤ n+1) :
    LinearMap.ker (law B L (P B n)) = cut B (e-(n+1)) 0 := by
  have hl : cut B (e-(n+1)) 0 ≤ LinearMap.ker (law B L (P B n)) := by
    apply cut_le B L
    · intro i hi _
      rw [LinearMap.mem_ker, pp, P_zero B (by omega)]
    · intro i _ _
      rw [LinearMap.mem_ker, py B L h, Y_stop B ht (by omega)]
  have hr : cut B (n+1) b ≤ LinearMap.range (law B L (P B n)) := by
    apply cut_le B L
    · intro i hi _
      exact ⟨P B (i-(n+1)), by rw [pp,show n+(i-(n+1))+1 = i by omega]⟩
    · intro i hi hi'
      omega
  have hw := Submodule.finrank_mono hr
  have hu := Submodule.finrank_mono hl
  have hv := (law B L (P B n)).finrank_range_add_finrank_ker
  have hd : finrank ℂ (Vec d) = e+b := by rw [finrank_eq_card_basis B]; simp [Idx]
  rw [hd] at hv
  rw [cut_rank] at hw hu
  exact (Submodule.eq_of_le_of_finrank_eq hl (by rw [cut_rank]; omega)).symm

end FiniteHilbert.TwoStrings
