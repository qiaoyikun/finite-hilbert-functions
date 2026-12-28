import FiniteHilbert.CommonCard
import FiniteHilbert.IndependentCross
import FiniteHilbert.MarkedCounting

/-!
# Varying the support with fixed weights

An assignment of new distinct values to the support preserves the
number of points of each multiplicity. The new values can be chosen
independently as soon as the base admits that many parameters.
-/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

open Parameters
variable {m n s t : ℕ} {L : Subfield ℂ}

/-- The number of distinct points of weight m. -/
def weightCount (u : Vec d) (m : ℕ) := (Marked.marks u (· = m)).card

def SameProfile (u v : Vec d) := distinct u = distinct v ∧ weightCount u = weightCount v

theorem SameBlocks.image_card (h : SameBlocks u v) (S : Finset (Fin d)) :
    (S.image u).card = (S.image v).card :=
  common_card h S

theorem SameBlocks.profile (h : SameBlocks u v) : SameProfile u v := by
  refine ⟨h.image_card _,?_⟩
  have he : mult u = mult v := by
    funext i
    have hb : block u i = block v i := by ext j; rw [mem_block,mem_block,h]
    rw [mult,mult,hb]
  funext m
  unfold weightCount Marked.marks
  rw [he]
  exact h.image_card _

theorem independent_blocks (hk : Available k (distinct u)) :
    ∃ v, SameBlocks u v ∧ IndependentSupport k v := by
  obtain ⟨x,hx⟩ := (available_tuple _ _).mp hk
  let e := (support u).equivFin
  let f : Fin d → Fin (distinct u) := fun i ↦ e ⟨u i,belongs u i⟩
  let v : Vec d := x ∘ f
  refine ⟨v,fun i j ↦ ?_,?_⟩
  · simp [v,f,hx.injective.eq_iff,e.injective.eq_iff]
  let g : Set.range v → Fin (distinct u) := fun z ↦ f z.property.choose
  have he : x ∘ g = (fun z : Set.range v ↦ z.val) := funext fun z ↦ z.property.choose_spec
  have hg : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    exact (congrFun he a).symm.trans ((congrArg x hab).trans (congrFun he b))
  unfold IndependentSupport
  rw [← he]
  exact hx.comp g hg

end FiniteHilbert.BinaryForms
