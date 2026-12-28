import FiniteHilbert.RationalPairs
import FiniteHilbert.ImaginaryQuadratic
import FiniteHilbert.PairedSlots

/-! Two divisors with one multiplicity pattern and the same matching
of their marked points under conjugation. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}
variable {ι κ : Type}
open Complex

theorem paired_mem (k : Subfield ℂ) (b : ι × Bool → ℚ) (j : ι × Bool) :
    paired (fun i ↦ (b i : ℂ)) j ∈ withI k := by
  have hi : I ∈ withI k := IntermediateField.subset_adjoin k _ rfl
  let F := (withI k).toSubfield
  have hq (i) : (b i : ℂ) ∈ F := SubfieldClass.ratCast_mem _ _
  rcases j with ⟨i,_|_⟩
  · exact F.add_mem (hq _) (F.mul_mem (hq _) hi)
  exact F.div_mem (F.neg_mem F.one_mem) (F.sub_mem (hq _) (F.mul_mem (hq _) hi))

theorem reflect_symmetry {f : Fin d → ι} {x y : ι → ℂ}
    (hx : Function.Injective x) (hy : Function.Injective y) (hc : ReflectsCross x y)
    (ht : TrivialSymmetry (x ∘ f)) : TrivialSymmetry (y ∘ f) := by
  intro π hπ
  have he := ht π (hc.images hx hy (a := f) (b := f ∘ π) hπ)
  exact funext fun i ↦ congrArg y (hx (congrFun he i))

theorem linear_mem (k : Subfield ℂ) (b : ι × Bool → ℚ) (j : ι × Bool) :
    linearPairs (fun i ↦ (b i : ℂ)) j ∈ withI k := by
  have hi : I ∈ withI k := IntermediateField.subset_adjoin k _ rfl
  let F := (withI k).toSubfield
  have hq (i) : (b i : ℂ) ∈ F := SubfieldClass.ratCast_mem _ _
  rcases j with ⟨i,_|_⟩
  · exact F.add_mem (hq _) (F.mul_mem (hq _) hi)
  exact F.sub_mem (hq _) (F.mul_mem (hq _) hi)

/-- The same transposition of each pair lifts to both lists, including repeats. -/
theorem flip_slots {e : Pairs u × Bool ≃ Set.range u}
    (he : ∀ p b, weightLabel u (e (p,b)) = p.fst) :
    ∃ π : Equiv.Perm (Fin d), ∀ i, let j := e.symm (slot u i)
      e.symm (slot u (π i)) = (j.1,!j.2) := by
  let f (x : Set.range u) := e ((e.symm x).1, !(e.symm x).2)
  have hf (x) : f (f x) = x := by simp [f]
  have hw (x) : weightLabel u (f x) = weightLabel u x := by
    obtain ⟨⟨p,b⟩,rfl⟩ := e.surjective x
    simp [f,he]
  obtain ⟨π,hπ⟩ := permute_slots (Function.LeftInverse.injective hf) hw
  exact ⟨π,fun i ↦ by simp [← hπ,f]⟩

theorem independent_slots (hs : 5 ≤ distinct u) {e : ι ≃ Set.range u} {x : ι → ℂ}
    (hx : AlgebraicIndependent ↥(⊥ : Subfield ℂ) x) : TrivialSymmetry (x ∘ e.symm ∘ slot u) := by
  have hf : Function.Surjective (e.symm ∘ slot u) := e.symm.surjective.comp (slot_surjective u)
  have hv : IndependentSupport ⊥ (x ∘ e.symm ∘ slot u) := by
    unfold IndependentSupport
    rw [hf.range_comp]
    exact hx.coe_range
  have hblocks : SameBlocks u (x ∘ e.symm ∘ slot u) := slot_blocks (hx.injective.comp e.symm.injective)
  exact independent_symmetry hv (hblocks.profile.1 ▸ hs)

structure PairedDivisors (u v w : Vec d) : Prop where
  ordinary : SameBlocks u v
  opposite : SameBlocks u w
  rigid₁ : TrivialSymmetry v
  rigid₂ : TrivialSymmetry w
  points₁ : ∀ k : Subfield ℂ, Set.range v ⊆ withI k
  points₂ : ∀ k : Subfield ℂ, Set.range w ⊆ withI k
  pairing : ∃ π : Equiv.Perm (Fin d), (∀ i, v (π i) = conjugation (v i)) ∧
    ∀ i, w (π i) * conjugation (w i) = -1

theorem paired_divisors (hs : 5 ≤ distinct u) (he : EvenWeights u) :
    ∃ v w, PairedDivisors u v w := by
  obtain ⟨e,hw⟩ := he.pairs
  letI : Countable ↥(⊥ : Subfield ℂ) := prime_countable
  obtain ⟨a,hr,hi⟩ := real_family (ι := Pairs u × Bool) (available_countable ⊥ _)
  obtain ⟨b,hb,hc,hp,hb',hc',hp'⟩ := rational_pairs hr hi
  let f := e.symm ∘ slot u
  let c := fun i ↦ (b i : ℂ)
  refine ⟨linearPairs c ∘ f,paired c ∘ f,slot_blocks (hb'.comp e.symm.injective),
    slot_blocks (hb.comp e.symm.injective),
    reflect_symmetry (linear_independent hi).injective hb' hc'
      (independent_slots (e := e) hs (linear_independent hi)),
    reflect_symmetry (paired_independent hi).injective hb hc
      (independent_slots (e := e) hs (paired_independent hi)),?_,?_,?_⟩
  · rintro k _ ⟨i,rfl⟩
    exact linear_mem k b (f i)
  · rintro k _ ⟨i,rfl⟩
    exact paired_mem k b (f i)
  obtain ⟨π,hπ⟩ := flip_slots hw
  refine ⟨π,fun i ↦ ?_,fun i ↦ ?_⟩
  · simp only [Function.comp_apply,f,hπ]
    exact hp' _ _
  simp only [Function.comp_apply,f,hπ]
  exact hp _ _

theorem PairedDivisors.antipodal (h : PairedDivisors u v w) : Antipodal conjugation w := by
  obtain ⟨π,_,hπ⟩ := h.pairing
  exact ⟨π,hπ⟩

end FiniteHilbert.BinaryForms.Ordered
