import FiniteHilbert.PolynomialFibres

/-!
# Characterization of finite-valued relations over a subfield

For the converse, quantify the common coefficient array and the
root. Each equality used below is over the given base field.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters MvPolynomial
namespace FiniteHilbert.Codes

variable {ι κ : Type} [Fintype ι] [Fintype κ] {N : ℕ} {k : Subfield ℂ}
  {R : Fibers.Relation ι κ}

omit [Fintype κ] in
private theorem root_test {I : Type} (k : Subfield ℂ) (c : DataIndex κ N → I) (t : I) :
    DefinedOver k {z : I → ℂ | (rootPolynomial (z ∘ c)).eval (z t) = 0} := by
  convert DefinedOver.eqn (∑ i : Fin (N+1),
    MvPolynomial.X (c (.inl i)) * MvPolynomial.X t ^ i.val : MvPolynomial I k) using 1
  ext z
  simp only [Set.mem_setOf_eq,rootPolynomial,fromCoeffs_eval,Function.comp_apply,
    map_sum,map_mul,MvPolynomial.aeval_X,map_pow]

private theorem output_test {I : Type} [Fintype I] (k : Subfield ℂ)
    (c : DataIndex κ N → I) (t : I) (y : κ → I) :
    DefinedOver k {z : I → ℂ | output (z ∘ c) (z t) = z ∘ y} := by
  have h (j : κ) := DefinedOver.eqn ((∑ i : Fin N,
    MvPolynomial.X (c (.inr (j,i))) * MvPolynomial.X t ^ i.val) -
      MvPolynomial.X (y j) : MvPolynomial I k)
  convert DefinedOver.iInter h using 1
  ext z
  simp only [Set.mem_setOf_eq,Set.mem_iInter,output,outputPolynomial,funext_iff,
    fromCoeffs_eval,Function.comp_apply,map_sum,map_mul,MvPolynomial.aeval_X,map_pow,map_sub,sub_eq_zero]

theorem graph_of_system {f : (ι → ℂ) → DataIndex κ N → ℂ}
    (h : PiecewiseRational k (fun u ↦ {f u})) (hs : ∀ u, Describes (f u) (R u)) :
    DefinedOver k (Fibers.graph R) := by
  let I := (ι ⊕ κ) ⊕ (DataIndex κ N ⊕ Unit)
  let u (i : ι) : I := .inl (.inl i)
  let y (j : κ) : I := .inl (.inr j)
  let c (l : DataIndex κ N) : I := .inr (.inl l)
  let t : I := .inr (.inr ())
  have hd := (h.defined.reindex (Sum.elim u c)).inter
    ((root_test k c t).inter (output_test k c t y))
  convert hd.project using 1
  ext z
  change z ∘ Sum.inr ∈ R (z ∘ Sum.inl) ↔ ∃ b : DataIndex κ N ⊕ Unit → ℂ,
    b ∘ Sum.inl = f (z ∘ Sum.inl) ∧ (rootPolynomial (b ∘ Sum.inl)).eval (b (.inr ())) = 0 ∧
      output (b ∘ Sum.inl) (b (.inr ())) = z ∘ Sum.inr
  rw [(hs _).mem_iff]
  constructor
  · rintro ⟨s,hr,he⟩
    exact ⟨Sum.elim (f (z ∘ Sum.inl)) (fun _ ↦ s),rfl,hr,he⟩
  rintro ⟨b,hb,hr,he⟩
  rw [hb] at hr he
  exact ⟨_,hr,he⟩

theorem polynomial_fibres_iff :
    DefinedOver k (Fibers.graph R) ∧ (∀ u, (R u).Finite) ↔
      ∃ (N : ℕ) (c : (ι → ℂ) → DataIndex κ N → ℂ),
        PiecewiseRational k (fun u ↦ {c u}) ∧ ∀ u, Describes (c u) (R u) := by
  refine ⟨fun h ↦ polynomial_fibres h.1 h.2,?_⟩
  rintro ⟨_,_,h,hs⟩
  exact ⟨graph_of_system h hs,fun u ↦ (hs u).finite⟩

end FiniteHilbert.Codes
