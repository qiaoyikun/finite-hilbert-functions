import FiniteHilbert.LongRules
import FiniteHilbert.StringSubspaces

/-!
# Recovering the two indices by ranks

For r use the kernel of multiplication by x^(a+1), and add m^(a+1)
to its square. For k use the kernel of multiplication by x^a. The
second kernel is annihilated by m^a on the source when k ≥ 2. For
k = 1 the inequality on the second index is automatic.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Binary.Long
open TwoStrings

variable {a s r k u l : ℕ} (B : BasisAt a s)

theorem sq (i : ℕ) :
    square B (rule s r k) i = TwoStrings.Y B (rule s r k) (i+r) + P B (i+(s+k-1)) := by
  simp [square,rule,value]

theorem sq_mem (h : Tail a s) (c : Cell a r k) (p i : ℕ) :
    square B (rule s r k) i ∈ productsOf (law B (rule s r k)) (cut B p 0) := by
  rw [← Nat.zero_add i, ← yy B _ (valid h c)]
  exact mul_mem_products (Y_cut B rfl le_rfl) (Y_cut B rfl (Nat.zero_le _))

theorem ann (h : Tail a s) (c : Cell a r k) {p n : ℕ}
    (hn : a ≤ n+1) (hp : n+1+p = a+s) (hk : a+1 ≤ n+k)
    (v : Vec (radicalDim (hilbert a s))) (hv : v ∈ powerFromOne (law B (rule s r k)) n) :
    cut B p 0 ≤ LinearMap.ker (law B (rule s r k) v) := by
  have hs := h.le
  have hr := c.start
  have hw := c.positive
  rw [power_cut B (valid h c)] at hv
  have hm (i j : ℕ) (hi : n ≤ i) : TwoStrings.Y B (rule s r k) (i+j+1) = 0 :=
    Y_stop B rfl (by omega)
  apply cut_le B (rule s r k)
  · intro j hj _
    rw [LinearMap.mem_ker, comm]
    suffices cut B n n ≤ LinearMap.ker (law B (rule s r k) (P B j)) from this hv
    apply cut_le B (rule s r k)
    · intro i hi _
      rw [LinearMap.mem_ker, pp, P_zero B (by omega)]
    · intro i hi _
      rw [LinearMap.mem_ker, py B _ (valid h c), Nat.add_comm j i, hm i j hi]
  intro j _ _
  rw [LinearMap.mem_ker, comm]
  suffices cut B n n ≤ LinearMap.ker (law B (rule s r k) (TwoStrings.Y B (rule s r k) j)) from
    this hv
  apply cut_le B (rule s r k)
  · intro i hi _
    rw [LinearMap.mem_ker, yp B _ (valid h c), Nat.add_comm j i, hm i j hi]
  · intro i hi _
    rw [LinearMap.mem_ker, yy B _ (valid h c), sq, Y_stop B rfl (by omega),
      P_zero B (by omega), zero_add]

theorem rank_r_space (h : Tail a s) (c : Cell a r k) :
    productsOf (law B (rule s r k)) (cut B (s-1) 0) ⊔
      powerFromOne (law B (rule s r k)) a = cut B a r := by
  have hs := h.le
  have ha := h.width
  have hk := c.positive
  rw [power_cut B (valid h c)]
  apply le_antisymm
  · refine sup_le (product_le B (valid h c) ?_ ?_ ?_) ?_
    · intro i j hi hj
      exact P_cut B (by omega)
    · intro i j hi _
      rw [Y_stop B rfl (by omega)]
      exact Submodule.zero_mem _
    · intro i j _ _
      rw [sq]
      exact Submodule.add_mem _ (Y_cut B rfl (by omega)) (P_cut B (by omega))
    apply cut_le B (rule s r k)
    · intro i hi _
      exact P_cut B hi
    · intro i hi hi'
      omega
  apply cut_le B (rule s r k)
  · intro i hi _
    exact Submodule.mem_sup_right (P_cut B hi)
  intro i hi _
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hh := sq_mem B h c (s-1) j
  rw [sq] at hh
  exact (Submodule.add_mem_iff_left _ (Submodule.mem_sup_right
    (P_cut B (q := a) (by omega : a ≤ j+(s+k-1))))).mp (Submodule.mem_sup_left hh)

theorem rank_r (h : Tail a s) (c : Cell a r k) :
    finrank ℂ (productsOf (law B (rule s r k)) (cut B (s-1) 0) ⊔
      powerFromOne (law B (rule s r k)) a : Submodule ℂ _) = s+(a-r) := by
  rw [rank_r_space B h c, cut_rank]
  omega

theorem rank_k_space (h : Tail a s) (c : Cell a r k) :
    productsOf (law B (rule s r k)) (cut B s 0) =
      Submodule.span ℂ (Set.range fun i : Fin (a+1-k) ↦ square B (rule s r k) i.val) := by
  have hs := h.le
  have hk := c.last
  have ha := h.width
  have ht := c.positive
  apply le_antisymm
  · apply product_le B (valid h c)
    · intro i j hi hj
      rw [P_zero B (by omega)]
      exact Submodule.zero_mem _
    · intro i j hi _
      rw [Y_stop B rfl (by omega)]
      exact Submodule.zero_mem _
    · intro i j _ _
      by_cases hi : i+j < a+1-k
      · exact Submodule.subset_span ⟨⟨i+j,hi⟩,rfl⟩
      rw [sq, Y_stop B rfl (by omega), P_zero B (by omega), zero_add]
      exact Submodule.zero_mem _
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact sq_mem B h c s _

theorem rank_k (h : Tail a s) (c : Cell a r k) :
    finrank ℂ (productsOf (law B (rule s r k)) (cut B s 0) ⊔
      powerFromOne (law B (rule s r k)) (a+s) : Submodule ℂ _) = a+1-k := by
  have hz := (member B h c).2.2.2.1
  rw [TwoStrings.degree] at hz
  rw [hz, sup_bot_eq, rank_k_space B h c]
  suffices LinearIndependent ℂ (fun i : Fin (a+1-k) ↦ square B (rule s r k) i.val) by
    rw [finrank_span_eq_card this, Fintype.card_fin]
  let T : EndVec (radicalDim (hilbert a s)) :=
    B.constr ℂ (Sum.elim (fun i ↦ B (.inl i)) fun _ ↦ 0)
  have hY (i : ℕ) : T (TwoStrings.Y B (rule s r k) i) = 0 := by
    by_cases hi : i < a
    · simp only [TwoStrings.Y, dif_pos hi, T, Basis.constr_basis, Sum.elim_inr]
    rw [Y_stop B rfl (le_of_not_gt hi), map_zero]
  let ι : Fin (a+1-k) → Idx (a+s) a :=
    fun i ↦ .inl ⟨i.val+(s+k-1),by have := c.positive; omega⟩
  have hi : Function.Injective ι := by
    intro i j e
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val (Sum.inl.inj e)))
  apply LinearIndependent.of_comp T
  have eq : T ∘ (fun i : Fin (a+1-k) ↦ square B (rule s r k) i.val) = B ∘ ι := by
    funext i
    rw [Function.comp_apply, sq, map_add, hY, zero_add]
    have he : i.val+(s+k-1) < a+s := by have := c.positive; omega
    simp only [P, dif_pos he, T, Basis.constr_basis, Sum.elim_inl, Function.comp_apply, ι]
  rw [eq]
  exact B.linearIndependent.comp _ hi

theorem monotone (h : Tail a s) (c : Cell a r k) (c' : Cell a u l)
    (hd : Degenerates (law B (rule s r k)) (law B (rule s u l))) :
    r ≤ u ∧ k ≤ l := by
  have ha := h.width
  have hs := h.le
  have hq (n p : ℕ) (hn : a ≤ n+1) (hp : n+1+p = a+s) :
      LinearMap.ker (law B (rule s u l) (PowerTest (P B 0) n (law B (rule s u l)))) =
        cut B p 0 := by
    rw [powerTest, shift_kernel B (valid h c') rfl hn, show a+s-(n+1) = p by omega]
  constructor
  · have hd' := hd.products_le (cut B (s-1) 0) (P B 0) a a
      (ann B h c (by omega) (by omega) (by have := c.positive; omega))
      (hq _ _ (by omega) (by omega))
    rw [rank_r B h c', rank_r B h c] at hd'
    have := c.width
    omega
  by_cases hk : k = 1
  · simpa only [hk] using c'.positive
  have hd' := hd.products_le (cut B s 0) (P B 0) (a-1) (a+s)
    (ann B h c (by omega) (by omega) (by have := c.positive; omega))
    (hq _ _ (by omega) (by omega))
  rw [rank_k B h c', rank_k B h c] at hd'
  have := c.last
  have := c.width
  omega

end FiniteHilbert.Binary.Long
