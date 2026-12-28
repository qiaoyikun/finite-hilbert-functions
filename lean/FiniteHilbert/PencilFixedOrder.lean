import FiniteHilbert.SimpleOrder
import FiniteHilbert.PencilOrderReduction
import FiniteHilbert.CubicObstruction
import FiniteHilbert.EssentialSample
import FiniteHilbert.CyclicSample
import FiniteHilbert.SquareObstruction

/-! The twenty-one fixed classes form a principal lower ideal, with its full order. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Four

theorem separated : Separated :=
  ⟨three_excludes,eight_excludes,nine_excludes,ten_excludes⟩

theorem fixed_iff (i j : Fin 21) : fixed i ≤ fixed j ↔ Under i j :=
  separated_iff.mp separated i j

def principal : coreOrder.Vertex ≃o Set.Iic (discrete 0) where
  toEquiv := Equiv.ofBijective (fun v ↦ ⟨fixed v.idx,fixed_range.mp ⟨_,rfl⟩⟩) (by
    constructor
    · intro i j h
      exact coreOrder.enum.symm.injective (fixed_inj (congrArg Subtype.val h))
    rintro ⟨x,hx⟩
    obtain ⟨i,rfl⟩ := fixed_range.mpr hx
    exact ⟨coreOrder.enum i,rfl⟩)
  map_rel_iff' := by
    intro i j
    exact fixed_iff i.idx j.idx

theorem fixed_counts :
    Nat.card (Set.Iic (discrete 0)) = 21 ∧ coverCount (Set.Iic (discrete 0)) = 33 := by
  rw [← Nat.card_congr principal.toEquiv,← coverCount_congr principal]
  exact core_counts

theorem fixed_arrow (i j : Fin 21) :
    Arrow (fixed i) (fixed j) ↔ j ∈ coreOrder.children i := by
  refine Iff.trans ?_ (coreOrder.edge_iff (coreOrder.enum j) (coreOrder.enum i))
  constructor
  · intro h
    refine ⟨lt_of_le_of_ne ((fixed_iff _ _).mp h.le)
      (fun e ↦ h.ne (congrArg fixed (coreOrder.enum.injective e))),?_⟩
    exact fun _ hx hy ↦ h.2 (core_lt ((coreOrder.lt_iff _ _).mp hx))
      (core_lt ((coreOrder.lt_iff _ _).mp hy))
  intro h
  refine ⟨core_lt ((coreOrder.lt_iff _ _).mp h.lt),?_⟩
  intro x hx hy
  obtain ⟨k,rfl⟩ := fixed_range.mpr (hy.le.trans (fixed_range.mp ⟨_,rfl⟩))
  apply h.2 (c := coreOrder.enum k)
  · exact lt_of_le_of_ne ((fixed_iff _ _).mp hx.le)
      fun e ↦ hx.ne (congrArg fixed (coreOrder.enum.injective e))
  exact lt_of_le_of_ne ((fixed_iff _ _).mp hy.le)
    fun e ↦ hy.ne (congrArg fixed (coreOrder.enum.injective e))

end FiniteHilbert.Segre.Four
