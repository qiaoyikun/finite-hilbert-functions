import FiniteHilbert.RootInvariants

/-! Lift a limit of tuples to an equality pattern before specialization. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Kronecker

open scoped Classical
variable {d k : ℕ} {u v : Vec d} {S : Set (Vec d)}

open MvPolynomial in
theorem tuple_witness (h : BinaryForms.Limit S v) :
    ∃ u ∈ S, Function.FactorsThrough v u := by
  let D := Finset.univ.filter fun p : Fin d × Fin d ↦ v p.1 ≠ v p.2
  let q : MvPolynomial (Fin d) ℂ := ∏ p ∈ D, (X p.1 - X p.2)
  have he (z : Vec d) : eval z q ≠ 0 ↔ Function.FactorsThrough v z := by
    simp only [q,map_prod,map_sub,eval_X,Finset.prod_ne_zero_iff,D,
      Finset.mem_filter,Finset.mem_univ,true_and,sub_ne_zero]
    exact ⟨fun e i j hij ↦ Classical.byContradiction fun hn ↦ e (i,j) hn hij,
      fun e p hn h ↦ hn (e h)⟩
  by_contra! hn
  exact (he v).mpr (fun _ _ h ↦ h) (h q fun z hz ↦ not_ne_iff.mp (mt (he z).mp (hn z hz)))

theorem support_of_factor (h : Function.FactorsThrough v u) :
    BinaryForms.distinct v ≤ BinaryForms.distinct u := by
  let f := Function.extend u v (fun _ ↦ 0)
  refine (Finset.card_le_card (show BinaryForms.support v ⊆ (BinaryForms.support u).image f
    from ?_)).trans Finset.card_image_le
  intro x hx
  obtain ⟨i,rfl⟩ := BinaryForms.mem_support.mp hx
  exact Finset.mem_image.mpr ⟨u i,BinaryForms.belongs u i,h.extend_apply (fun _ ↦ 0) i⟩

theorem elementary_support (h : BinaryForms.Limit (elementary '' S) (elementary v))
    (hs : ∀ u ∈ S, BinaryForms.distinct u ≤ k) : BinaryForms.distinct v ≤ k := by
  obtain ⟨σ,hσ⟩ := order_lift h
  obtain ⟨u,hu,he⟩ := tuple_witness hσ
  rw [← distinct_perm v σ]
  exact (support_of_factor he).trans (hs u hu)

end FiniteHilbert.Segre.Kronecker
