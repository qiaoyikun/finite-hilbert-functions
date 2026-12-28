import FiniteHilbert.InterpolationArray
import FiniteHilbert.RationalEncoding

/-!
# Constructibility of the decoding coefficients

Two tests specify the array. Entries above the degree bound must
vanish. No point of the fibre may violate the evaluation identities.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters
namespace FiniteHilbert.Codes

variable {ι κ : Type} [Fintype ι] [Fintype κ] {R : Fibers.Relation ι κ} {N : ℕ}

private theorem padding_graph (hr : ConstructibleSet (Fibers.graph R)) (hf : ∀ u, (R u).Finite)
    (N : ℕ) : ConstructibleSet {z : ι ⊕ κ × Fin N → ℂ |
      ∀ p : κ × Fin N, (R (z ∘ Sum.inl)).ncard ≤ p.2.val → z (.inr p) = 0} := by
  have h (p : κ × Fin N) := ((Uniform.at_most hr hf p.2.val).preimage
    (f := fun z : ι ⊕ κ × Fin N → ℂ ↦ z ∘ Sum.inl)
    (fun _ ↦ PolyOn.coord id _)).compl.union
      (constructible_zero (PolyOn.coord id (.inr p)))
  convert constructible_iInter h using 1
  ext z
  simp only [Set.mem_setOf_eq,Set.mem_iInter,Set.mem_union,Set.mem_compl_iff,
    Set.mem_preimage,id_eq,or_iff_not_imp_left,not_not]

private theorem evaluation_graph (hr : ConstructibleSet (Fibers.graph R)) (N a : ℕ) :
    ConstructibleSet {z : ι ⊕ κ × Fin N → ℂ | ∀ x ∈ R (z ∘ Sum.inl), ∀ j,
      (∑ i : Fin N, z (.inr (j,i)) * linear a x ^ i.val) = x j} := by
  let I := (ι ⊕ κ × Fin N) ⊕ κ
  let u (z : I → ℂ) (i : ι) := z (.inl (.inl i))
  let x (z : I → ℂ) := z ∘ Sum.inr
  let c (z : I → ℂ) (i : κ × Fin N) := z (.inl (.inr i))
  have hx (j : κ) : PolyOn id (fun z ↦ x z j) := PolyOn.coord id _
  have hc (p) : PolyOn id (fun z ↦ c z p) := PolyOn.coord id _
  have hg := Uniform.pull hr u x (fun _ ↦ PolyOn.coord id _) hx
  have he (j : κ) := constructible_eq (PolyOn.sum (fun i : Fin N ↦
    (hc (j,i)).mul ((linear_poly hx a).pow i.val))) (hx j)
  convert (hg.inter (constructible_iInter he).compl).project.compl using 1
  ext z
  simp only [Set.mem_setOf_eq,Set.mem_compl_iff,Set.mem_inter_iff,Set.mem_iInter,
    not_exists,not_and,not_not]
  rfl

theorem interpolation_graph (hr : ConstructibleSet (Fibers.graph R)) (hf : ∀ u, (R u).Finite)
    (hb : ∀ u, (R u).ncard ≤ N) :
    ConstructibleMap (fun u ↦ interpolationList (hf u) N) := by
  obtain ⟨B,hB⟩ := first_uniform hr hf
  have hv (a : Fin (B+1)) := ((first_def hr hf a.val).preimage
    (f := fun z : ι ⊕ κ × Fin N → ℂ ↦ z ∘ Sum.inl)
    (fun _ ↦ PolyOn.coord id _)).inter (evaluation_graph hr N a.val)
  unfold ConstructibleMap
  convert (padding_graph hr hf N).inter (constructible_iUnion hv) using 1
  ext z
  rw [Fibers.graph,Set.mem_setOf_eq,Set.mem_singleton_iff,interpolationList_iff _ (hb _),
    Set.mem_inter_iff,Set.mem_iUnion]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_,?_⟩
  · exact ⟨⟨_,Nat.lt_succ_of_le (hB (z ∘ Sum.inl))⟩,rfl,h⟩
  rintro ⟨a,ha,h⟩
  change first (hf (z ∘ Sum.inl)) = a.val at ha
  rw [ha]
  exact h


theorem interpolation_rational {k : Subfield ℂ} (h : DefinedOver k (Fibers.graph R))
    (hf : ∀ u, (R u).Finite) (hb : ∀ u, (R u).ncard ≤ N) :
    PiecewiseRational k (fun u ↦ {interpolationList (hf u) N}) := by
  apply rational_map (interpolation_graph h.constructible hf hb)
  intro σ hσ u
  funext i
  rw [interpolationList,← interpolant_twist h.stable hf hσ,Polynomial.coeff_map]
  rfl

end FiniteHilbert.Codes
