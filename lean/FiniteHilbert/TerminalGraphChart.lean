import FiniteHilbert.TerminalGraph

/-!
# The normalized quotient of a graph
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) {u : Marks H} (a : Entry u)

theorem graph_mem (f : h.Parameter a) {x : Trunc H} :
    x ∈ (h.graphPoint a f).J ↔ ∃ z, (h.graph a f z).val = x := by
  constructor
  · intro hx
    let w : W H := ⟨x,(h.subspace (h.graphPoint a f).mem).1 hx⟩
    have hw : w ∈ plane (h.graphPoint a f) := hx
    rw [graphPoint,plane_present] at hw
    obtain ⟨z,hz⟩ := hw
    exact ⟨z,congrArg Subtype.val hz⟩
  rintro ⟨z,rfl⟩
  change h.graph a f z ∈ plane (h.graphPoint a f)
  rw [graphPoint,plane_present]
  exact ⟨z,rfl⟩

def variation (f : h.Parameter a) : QuotMap H :=
  a.q.comp ((W H).subtype.comp ((LinearMap.ker (h.restrict a)).subtype.comp
    (f.comp (h.relationPart a))))

theorem variation_apply (f : h.Parameter a) (x) :
    h.variation a f x = a.q (f (h.relationPart a x)).val.val := rfl

theorem relationPart_mark (i) : h.relationPart a (u i) = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  rw [relationPart_val,residual_apply,a.norm.1,section_basis,sub_self]
  rfl

theorem graph_normalized (f : h.Parameter a) :
    Normalized (h.graphPoint a f) u (a.q - h.variation a f) := by
  constructor
  · intro i
    rw [LinearMap.sub_apply,variation_apply,relationPart_mark,map_zero]
    change a.q (u i) - a.q 0 = _
    rw [map_zero,sub_zero,a.norm.1]
  intro x
  rw [LinearMap.sub_apply,variation_apply,graph_mem]
  constructor
  · intro he
    let z := h.relationPart a x
    let y := f z
    have hm : x - y.val.val ∈ a.point.J := (a.norm.2 _).mp ((map_sub a.q _ _).trans he)
    have hd : h.relationPart a (x-y.val.val) = z := by
      rw [map_sub,h.relationPart_zero]
      exact Subtype.ext (Subtype.ext (sub_zero z.val.val))
    have hf := residual_fix a hm
    rw [← relationPart_val h,hd] at hf
    refine ⟨z,?_⟩
    exact (eq_sub_iff_add_eq.mp hf)
  rintro ⟨z,rfl⟩
  rw [graph_part,graph_val,Submodule.coe_add,map_add,(a.norm.2 z.val.val).mpr z.property,zero_add,
    sub_self]

def graphEntry (f : h.Parameter a) : Entry u := ⟨_,_,h.graph_normalized a f⟩

def slope (b : Entry u) : h.Parameter a :=
  LinearMap.codRestrict _ (((h.restrict b).comp (plane a.point).subtype) -
    (plane a.point).subtype) fun x ↦ by
      change h.restrict a (h.restrict b x.val - x.val) = 0
      apply Subtype.ext
      change residual a (residual b x.val.val - x.val.val) = 0
      rw [map_sub,residual_mul,sub_self]

theorem slope_val (b : Entry u) (x) :
    (h.slope a b x).val = h.restrict b x.val - x.val := rfl

theorem graph_slope (b : Entry u) (x) :
    h.graph a (h.slope a b) x = h.restrict b x.val := by
  rw [graph_val,slope_val,add_sub_cancel]

theorem graphPoint_slope (b : Entry u) : h.graphPoint a (h.slope a b) = b.point := by
  have := finiteDimensional_trunc H
  apply h.plane_injective
  rw [graphPoint,plane_present]
  refine Submodule.eq_of_le_of_finrank_eq ?_ ((h.graph_dim a _).trans (h.plane_dim b.point).symm)
  rintro _ ⟨x,rfl⟩
  rw [graph_slope]
  exact h.restrict_mem _ _


theorem graphEntry_onto : Function.Surjective (h.graphEntry a) := by
  rintro ⟨b,q,hq⟩
  let t : Entry u := ⟨b,q,hq⟩
  refine ⟨h.slope a t,?_⟩
  have he : (h.graphEntry a (h.slope a t)).point = b := h.graphPoint_slope a t
  generalize h.graphEntry a (h.slope a t) = s at he ⊢
  obtain ⟨b',q',hq'⟩ := s
  change b' = b at he
  subst b'
  obtain rfl := hq'.unique hq
  rfl

end FiniteHilbert.Terminal.Shape
