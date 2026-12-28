import FiniteHilbert.TerminalOneDiagram
import FiniteHilbert.MarkedDiagramIso

/-!
# Classification by finite marked diagrams in terminal modality one
-/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Parameters
open FiniteHilbert.CofiniteDiagram
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) (hp : r * lastSize H = embDim H ^ 2)
variable {K : HF} {s : ℕ} (g : Shape K s) (hg : s * lastSize K = embDim K ^ 2)
include h hp

theorem one_card : Nonempty (Classes H ≃ ℂ) := by
  haveI : Infinite (Classes H) := not_finite_iff_infinite.mp
    fun hf ↦ hp.not_lt (h.finite_iff.mp hf)
  obtain ⟨e⟩ := (Moduli.constructible_classes H).continuum Set.infinite_univ
  exact ⟨(Equiv.Set.univ _).symm.trans e⟩

include g hg in
theorem one_classification : Nonempty (Classes H ≃o Classes K) ↔
    Nonempty (CofiniteDiagram.Marked (Classes H) (Classes K)) := by
  obtain ⟨e⟩ := h.typical_card hp
  obtain ⟨f⟩ := g.typical_card hg
  exact CofiniteDiagram.classification (e.trans f.symm)

omit h hp in
def fromHomeomorph (e : Classes H ≃ₜ Classes K) : Classes H ≃o Classes K where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro x y
    change e x ≤ e y ↔ x ≤ y
    rw [← Moduli.specializes_iff,← Moduli.specializes_iff]
    exact ⟨fun t ↦ by simpa using t.map e.symm.continuous,
      fun t ↦ t.map e.continuous⟩

def one_equiv : (Classes H ≃ₜ Classes K) ≃ (Classes H ≃o Classes K) where
  toFun := fromHomeomorph
  invFun := h.one_homeomorph hp g hg
  left_inv _ := rfl
  right_inv _ := rfl

open Cardinal

theorem one_isos (e : Classes H ≃o Classes K) :
    #(Classes H ≃o Classes K) = 2 ^ Cardinal.lift.{1} #ℂ := by
  obtain ⟨q⟩ := h.one_card hp
  obtain ⟨t⟩ := h.typical_card hp
  haveI : Infinite (Classes H) := q.infinite_iff.mpr inferInstance
  have hc := Cardinal.mk_congr_lift q
  rw [Cardinal.lift_id'] at hc
  rw [← hc,← mk_perm_eq_two_power]
  let u := q.trans t.symm
  let v := u.trans (CofiniteDiagram.restrict e).1
  refine le_antisymm ?_ ?_
  · refine mk_le_of_injective (f := fun f : Classes H ≃o Classes K ↦
      (f.trans e.symm).toEquiv) ?_
    intro f g he
    ext x
    exact e.symm.injective (Equiv.congr_fun he x)
  let toIso := fun f : Equiv.Perm (Classes H) ↦ CofiniteDiagram.allIsos.symm
    (u.symm.trans (f.trans v),(CofiniteDiagram.restrict e).2)
  refine mk_le_of_injective (f := toIso) ?_
  intro f g he
  have hm := congrArg Prod.fst (CofiniteDiagram.allIsos.symm.injective he)
  ext x
  have he' := Equiv.congr_fun hm (u x)
  apply v.injective
  simpa only [Equiv.trans_apply,Equiv.symm_apply_apply] using he'

include g hg in
theorem one_homeomorphisms (e : Classes H ≃ₜ Classes K) :
    #(Classes H ≃ₜ Classes K) = 2 ^ Cardinal.lift.{1} #ℂ := by
  rw [mk_congr (h.one_equiv hp g hg), h.one_isos hp (fromHomeomorph e)]

end FiniteHilbert.Terminal.Shape
