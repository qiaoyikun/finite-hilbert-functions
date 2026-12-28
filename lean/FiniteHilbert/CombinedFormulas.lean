import FiniteHilbert.PiecewiseRational

/-!
# A common rational partition for multiple outputs
-/

noncomputable section
open HilbertModality MvPolynomial
namespace FiniteHilbert.Parameters

variable {ι κ τ : Type} {k : Subfield ℂ}

theorem DefinedOver.reindex {S : Set (ι → ℂ)} (h : DefinedOver k S) (q : ι → κ) :
    DefinedOver k {z : κ → ℂ | z ∘ q ∈ S} := by
  induction h with
  | eqn p =>
    convert DefinedOver.eqn (rename q p) using 1
    ext z
    simp only [Set.mem_setOf_eq,aeval_rename]
  | univ => exact DefinedOver.univ
  | inter _ _ hu hv => exact hu.inter hv
  | union _ _ hu hv => exact hu.union hv
  | compl _ hu => exact hu.compl

theorem PiecewiseRational.pair {f : (ι → ℂ) → κ → ℂ} {g : (ι → ℂ) → τ → ℂ}
    [Fintype ι] [Fintype κ] [Fintype τ]
    (hf : PiecewiseRational k (fun u ↦ {f u})) (hg : PiecewiseRational k (fun u ↦ {g u})) :
    PiecewiseRational k (fun u ↦ {Sum.elim (f u) (g u)}) := by
  apply DefinedOver.piecewise _ (fun _ ↦ Set.subsingleton_singleton)
  let l : ι ⊕ κ → ι ⊕ (κ ⊕ τ) := Sum.map id Sum.inl
  let r : ι ⊕ τ → ι ⊕ (κ ⊕ τ) := Sum.map id Sum.inr
  convert (hf.defined.reindex l).inter (hg.defined.reindex r) using 1
  ext z
  change z ∘ Sum.inr = Sum.elim (f (z ∘ Sum.inl)) (g (z ∘ Sum.inl)) ↔
    (z ∘ Sum.inr) ∘ Sum.inl = f (z ∘ Sum.inl) ∧ (z ∘ Sum.inr) ∘ Sum.inr = g (z ∘ Sum.inl)
  constructor
  · intro h
    rw [h]
    exact ⟨rfl,rfl⟩
  rintro ⟨ha,hb⟩
  funext i
  cases i with
  | inl i => exact congrFun ha i
  | inr i => exact congrFun hb i

end FiniteHilbert.Parameters
