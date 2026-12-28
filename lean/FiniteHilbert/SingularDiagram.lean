import FiniteHilbert.NineSingular

/-! Isomorphisms onto two lower sets, and cover tests in the full algebra orders. -/
noncomputable section
open HilbertModality FiniteHilbert.SymSq
namespace FiniteHilbert.SingularPencil.FourVariables

def dualLocus : Set (Classes [1,4,8]) := polar.symm ⁻¹' locus 4

theorem dual_iff (b : Classes [1,4,8]) :
    b ∈ dualLocus ↔ ∃ (a : Classes [1,4,2]) (A : Projection 4 2),
        DualPair a b ∧ law A ∈ orbit a ∧ Singular A := by
  constructor
  · rintro ⟨A,ha,hs⟩
    exact ⟨polar.symm b,A,by simpa using polar_pair (polar.symm b),ha,hs⟩
  rintro ⟨a,A,h,ha,hs⟩
  rw [h.unique (polar_pair a)]
  change polar.symm (polar a) ∈ locus 4
  rw [polar.symm_apply_apply]
  exact ⟨A,ha,hs⟩

theorem dual_lower : IsLowerSet dualLocus :=
  fun _ _ h ↦ lower 4 (polar.symm.monotone h)

def diagram : nine.Vertex ≃o locus 4 :=
  (OrderEmbedding.orderIso (f := embed)).trans (OrderIso.setCongr _ _ embed_range)

def dualDiagram : nine.Vertex ≃o dualLocus :=
  diagram.trans
    { toFun := fun a ↦ ⟨polar a.val,by
        change polar.symm (polar a.val) ∈ locus 4
        rw [polar.symm_apply_apply]
        exact a.property⟩
      invFun := fun b ↦ ⟨polar.symm b.val,b.property⟩
      left_inv := fun a ↦ Subtype.ext (polar.symm_apply_apply _)
      right_inv := fun b ↦ Subtype.ext (polar.apply_symm_apply _)
      map_rel_iff' := polar.le_iff_le }

theorem arrow_iff (i j : nine.Vertex) :
    Arrow (diagram i).val (diagram j).val ↔ j.idx ∈ nine.children i.idx := by
  change Arrow (embed i) (embed j) ↔ _
  rw [← nine.edge_iff]
  constructor
  · rintro ⟨h,he⟩
    exact ⟨embed.lt_iff_lt.mp h,fun _ hu hv ↦
      he (embed.lt_iff_lt.mpr hu) (embed.lt_iff_lt.mpr hv)⟩
  rintro ⟨h,he⟩
  refine ⟨embed.lt_iff_lt.mpr h,?_⟩
  intro c hu hv
  obtain ⟨k,rfl⟩ := embed_lower hv.le (Set.mem_range_self i)
  exact he (embed.lt_iff_lt.mp hu) (embed.lt_iff_lt.mp hv)

theorem dual_arrow_iff (i j : nine.Vertex) :
    Arrow (dualDiagram i).val (dualDiagram j).val ↔ j.idx ∈ nine.children i.idx :=
  polar.map_covBy.trans (arrow_iff i j)

theorem counts :
    Nat.card (locus 4) = 9 ∧ coverCount (locus 4) = 10 ∧
    Nat.card dualLocus = 9 ∧ coverCount dualLocus = 10 := by
  have hc : coverCount nine.Vertex = 10 := by rw [nine.covers]; decide
  rw [← Nat.card_congr diagram.toEquiv,← coverCount_congr diagram,
    ← Nat.card_congr dualDiagram.toEquiv,← coverCount_congr dualDiagram,nine.vertices,hc]
  exact ⟨rfl,rfl,rfl,rfl⟩

end FiniteHilbert.SingularPencil.FourVariables
