import FiniteHilbert.RelabelDeterminant

/-! A constructible domain for all injective changes of the root labels. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
variable {ι : ℂ → Fin n} {f g : ℂ → ℂ}

def labelDomain (L : Blocks ℂ) (ι : ℂ → Fin n) : Set (Vec n) :=
  {v | Set.InjOn (v ∘ ι) (rootsOf L)}

theorem label_constructible (L : Blocks ℂ) (ι : ℂ → Fin n) :
    ConstructibleSet (labelDomain L ι) := by
  let I := ↥(rootsOf L)
  let P (a b : I) := {v : Vec n | v (ι a) = v (ι b) → a = b}
  have he : labelDomain L ι = ⋂ a : I, ⋂ b : I, P a b := by
    ext v
    simp only [Set.mem_iInter]
    constructor
    · intro h a b hab
      exact Subtype.ext (h a.property b.property hab)
    intro h a ha b hb hab
    exact congrArg Subtype.val (h ⟨a,ha⟩ ⟨b,hb⟩ hab)
  rw [he]
  refine constructible_iInter fun a ↦ constructible_iInter fun b ↦ ?_
  by_cases hab : a = b
  · simpa [P,hab] using (constructible_univ (ι := Fin n))
  have hp : P a b = {v : Vec n | v (ι a) = v (ι b)}ᶜ := by
    ext v
    simp [P,hab]
  rw [hp]
  exact (constructible_eq (PolyOn.coord id _) (PolyOn.coord id _)).compl

theorem relabel_congr (he : Set.EqOn f g (rootsOf L)) :
    relabel L f = relabel L g := by
  apply List.map_congr_left
  intro z hz
  exact Prod.ext (he (in_support hz)) rfl

theorem on_domain (hi : Positions L u ι) (hf : Set.InjOn f (rootsOf L)) :
    f ∘ u ∈ labelDomain L ι ∧ relabel L ((f ∘ u) ∘ ι) = relabel L f := by
  have he : Set.EqOn ((f ∘ u) ∘ ι) f (rootsOf L) :=
    fun _ ht ↦ congrArg f (hi.at_root ht)
  exact ⟨hf.congr he.symm,relabel_congr he⟩

end FiniteHilbert.Segre.Determinants
