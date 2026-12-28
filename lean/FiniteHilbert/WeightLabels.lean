import FiniteHilbert.LabelledNodes
import FiniteHilbert.WeightProfile
import FiniteHilbert.MarkPartners

/-! Recording the weights of the distinct support points. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

open Parameters
def slot (u : Vec d) (i : Fin d) : Set.range u := ⟨u i,i,rfl⟩

theorem slot_surjective (u : Vec d) : Function.Surjective (slot u) := by
  rintro ⟨_,i,rfl⟩
  exact ⟨i,rfl⟩

def weightLabel (u : Vec d) (z : Set.range u) : Fin (d+1) :=
  ⟨mult u z.property.choose,Nat.lt_succ_of_le (mult_le u _)⟩

@[simp] theorem label_slot (u : Vec d) (i : Fin d) :
    (weightLabel u (slot u i)).val = mult u i :=
  Marked.multiplicity_eq (slot u i).property.choose_spec

theorem label_count (u : Vec d) (a : Fin (d+1)) :
    Nat.card {z : Set.range u // weightLabel u z = a} = weightCount u a.val := by
  let f : {z : Set.range u // weightLabel u z = a} → ↥(Marked.marks u (· = a.val)) := fun z ↦
    ⟨z.val.val,Marked.mem_marks.mpr
      ⟨z.val.property.choose,congrArg Fin.val z.property,z.val.property.choose_spec⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b he
      have eq : (f a).val = (f b).val := congrArg Subtype.val he
      exact Subtype.ext (Subtype.ext eq)
    rintro ⟨x,hx⟩
    obtain ⟨i,hi,rfl⟩ := Marked.mem_marks.mp hx
    exact ⟨⟨slot u i,Fin.ext ((label_slot u i).trans hi)⟩,rfl⟩
  simpa [weightCount] using Nat.card_congr (Equiv.ofBijective f hf)

theorem degrees_of_weights (h : ∀ m, 0 < weightCount u m → HasDegree k (weightCount u m)) :
    LabelDegrees k (weightLabel u) := by
  intro a
  rw [label_count]
  exact h _

variable {y : Set.range u → ℂ}

theorem slot_blocks (hy : Function.Injective y) : SameBlocks u (y ∘ slot u) := by
  intro i j
  rw [Function.comp_apply,Function.comp_apply,hy.eq_iff,Subtype.ext_iff]
  rfl

theorem slot_mult (hy : Function.Injective y) (i : Fin d) :
    mult (y ∘ slot u) i = mult u i := by
  have hb : block (y ∘ slot u) i = block u i := by
    ext j
    rw [mem_block,mem_block,(slot_blocks hy j i).symm]
  rw [mult,mult,hb]

end FiniteHilbert.BinaryForms
