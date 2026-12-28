import FiniteHilbert.OddCoordinates
import FiniteHilbert.MarkSwaps

/-! A stable set of normalized markings which individually distinguish
their support points gives equivariant labels for the bracket construction. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Brackets
open BinaryForms Parameters Descent
open scoped Classical

variable {d : ℕ} {u : Vec d} {k L : Subfield ℂ} {hd : 2 ≤ d}
  {σ : ℂ ≃+* ℂ} {B : Finset (Vec (d+1))} {P : ℕ → Prop}

structure StableMarks (L : Subfield ℂ) (u : Vec d) (B : Finset (Vec (d+1))) : Prop where
  occurs : ∀ z ∈ B, ∃ i, Marked.vector u i = z
  stable : ∀ σ, Fixes L ∅ σ → ∀ z ∈ B, σ ∘ z ∈ B
  unique : ∀ i j, Marked.vector u i ∈ B → Marked.vector u i = Marked.vector u j → u i = u j

theorem StableMarks.permute (h : StableMarks L u B) (hs : Fixes L ∅ σ) :
    ∃ e : Equiv.Perm ↥B, ∀ z, σ ∘ z.val = (e z).val := by
  let f (z : ↥B) : ↥B := ⟨_,h.stable σ hs z.val z.property⟩
  have hf : Function.Injective f := by
    intro x y he
    refine Subtype.ext (funext fun i ↦ σ.injective ?_)
    exact congrFun (congrArg Subtype.val he) i
  exact ⟨Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩,fun _ ↦ rfl⟩

theorem projective_permutation (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
    (hs : Fixes L ∅ σ) :
    ∃ π : Equiv.Perm (Fin d), Mobius (u ∘ π) (σ ∘ u) ∧
      ∀ i, σ ∘ Marked.vector u i = Marked.vector u (π i) := by
  have h : Fixes (moduliField k ((relationDiagram hd).map u)) ∅ σ :=
    ⟨fun z hz ↦ hs.1 z (hL hz),hs.2⟩
  have hf := (fixes_moduliField.mp h).2
  rw [Marked.twist σ hd,(relationDiagram hd).same] at hf
  obtain ⟨π,hπ⟩ := hf
  refine ⟨π,(descent (RingHom.id ℂ) _ _).mp (images.inverse hπ),fun i ↦ ?_⟩
  rw [← Marked.vector_map]
  exact Marked.vector_match π hπ i

theorem StableMarks.labels (h : StableMarks L u B)
    (hL : moduliField k ((relationDiagram hd).map u) ≤ L) :
    ∃ (j : ↥B → Fin d) (l : ↥B → ℂ), Function.Injective (u ∘ j) ∧
      Function.Injective l ∧ Equivariant L u j l := by
  choose j hj using fun z : ↥B ↦ h.occurs z.val z.property
  obtain ⟨a,ha⟩ := Codes.some_linear B.finite_toSet
  refine ⟨j,fun z ↦ Codes.linear a z.val,?_,?_,?_⟩
  · intro z w he
    exact Subtype.ext ((hj z).symm.trans ((Marked.same_point he).trans (hj w)))
  · exact fun z w he ↦ Subtype.ext (ha z.property w.property he)
  intro σ hs
  obtain ⟨π,hp,hv⟩ := projective_permutation hL hs
  obtain ⟨e,he⟩ := h.permute hs
  refine ⟨π,e,hp,fun z ↦ ?_,fun z ↦ ?_⟩
  · have hv' : Marked.vector u (π (j z)) = (e z).val := by rw [← hv,hj,he]
    exact h.unique _ _ (hv'.symm ▸ (e z).property) (hv'.trans (hj (e z)).symm)
  rw [← Codes.linear_map,he]

end FiniteHilbert.Brackets
