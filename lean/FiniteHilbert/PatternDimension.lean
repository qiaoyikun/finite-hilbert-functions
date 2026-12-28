import FiniteHilbert.TupleSections

/-!
# The dimensions of a pattern and its table locus

Every pattern admits a countable base. Applying the two spectrum
formulas over this base gives a purely geometric relation between
the two dimensions when the sum of orbit dimensions is constant.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Parameters
namespace FiniteHilbert.Diagrams

variable {H : HF} {n : ℕ} {P : (Fin n → Classes H) → Prop}
  {k : Subfield ℂ} {j : ℕ} {x : Fin n → Classes H}

theorem Testable.countable_base (hp : Testable P) :
    ∃ K : Subfield ℂ, Countable K ∧ Preserved K P := by
  obtain ⟨K,hK,h⟩ := Parameters.countable_base (testable_codes.mp hp)
  refine ⟨K,hK,fun σ hσ x hx ↦ ?_⟩
  obtain ⟨y,hy,he⟩ := h σ hσ _ ⟨x,hx,rfl⟩
  have heq := tupleCode_injective (he.trans (tupleCode_twist σ x).symm)
  exact heq ▸ (show P y from hy)

theorem Testable.code_weight (hp : Testable P) (hw : ∀ x, P x → weight x = j)
    (hn : ∃ x, P x) :
    ∃ r, affineDim (codeSet P) = natDim r ∧ affineDim (tuples P) = natDim (r+j) := by
  obtain ⟨K,hK,hs⟩ := hp.countable_base
  obtain ⟨r,⟨⟨x,hx,he⟩,hu⟩,hd⟩ := fixed_weight hp hs hw hn
  obtain ⟨s,hs'⟩ := Fibers.affine_nat (S := codeSet P) ⟨_,x,hx,rfl⟩
  have h1 := natDim_le_natDim.mp (((pattern_over hp hs r).mpr ⟨x,hx,he⟩).1.trans_eq hs')
  have h2 : s ≤ r := hu ((pattern_over hp hs s).mp ⟨hs'.ge,available_countable K _⟩)
  exact ⟨r,hs'.trans (congrArg natDim (le_antisymm h2 h1)),hd⟩

theorem parameter_weight_bound (hp : Testable P) (hs : Preserved k P) (hx : P x) :
    natDim (parameters k x + weight x) ≤ affineDim (tuples P) := by
  let Q := fun y ↦ P y ∧ ∀ i, y i ∈ Moduli.stratum H (orbitDimension (x i))
  have hq : Testable Q := hp.and (Testable.every fun i ↦ Testable.unary
    (constructible_stratum H (orbitDimension (x i))) i)
  have hq' : Preserved k Q := fun σ hσ y hy ↦
    ⟨hs σ hσ y hy.1,fun i ↦ (hσ.dimension (y i)).trans (hy.2 i)⟩
  have hw : ∀ y, Q y → weight y = weight x := fun _ hy ↦
    Finset.sum_congr rfl fun i _ ↦ hy.2 i
  have hx' : Q x := ⟨hx,fun _ ↦ rfl⟩
  obtain ⟨r,hr,hd⟩ := hq.code_weight hw ⟨x,hx'⟩
  have he := ((pattern_over hq hq' _).mpr ⟨x,hx',rfl⟩).1.trans_eq hr
  have hm : tuples Q ⊆ tuples P := by
    rintro z ⟨y,hy,hz⟩
    exact ⟨y,hy.1,hz⟩
  refine le_trans ?_ (affineDim_mono hm)
  rw [hd,natDim_le_natDim]
  exact Nat.add_le_add_right (natDim_le_natDim.mp he) _


theorem tuples_dimension_over (hp : Testable P) (hs : Preserved k P) {d : ℕ}
    (hav : Available k d) :
    natDim d ≤ affineDim (tuples P) ↔ ∃ x, P x ∧ d ≤ parameters k x + weight x := by
  constructor
  · intro hd
    obtain ⟨z,⟨x,hx,hz⟩,he⟩ :=
      (hs.stable.dimension_iff hp.tuples_constructible d).mp ⟨hd,hav⟩
    exact ⟨x,hx,((represents_over k x d).mp ⟨z,hz,he⟩).1.2⟩
  rintro ⟨x,hx,hd⟩
  exact (natDim_le_natDim.mpr hd).trans (parameter_weight_bound hp hs hx)

theorem maximum_weighted_rank (hp : Testable P) (hs : Preserved k P) {d : ℕ}
    (hd : affineDim (tuples P) = natDim d) (hav : Available k d) :
    IsGreatest {m | ∃ x, P x ∧ parameters k x + weight x = m} d := by
  have h (x) (hx : P x) := natDim_le_natDim.mp ((parameter_weight_bound hp hs hx).trans_eq hd)
  obtain ⟨x,hx,he⟩ := (tuples_dimension_over hp hs hav).mp hd.ge
  refine ⟨⟨x,hx,le_antisymm (h x hx) he⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact h y hy

end FiniteHilbert.Diagrams
