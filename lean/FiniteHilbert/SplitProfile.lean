import FiniteHilbert.SplitMotion

/-! The split vertices of a fixed support profile. Up to three points
there is only one. Beyond three points every base parameter counts
up to a finite fibre. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical
open Presentation

variable {H : HF} {d : ℕ} {u v w : Vec d} {x y z : Classes H}
open Parameters Descent
variable {k : Subfield ℂ}
variable (D : Diagram H d) {S : Set (Classes H)}
open Cardinal

def Diagram.split (k : Subfield ℂ) : Set (Classes H) :=
  {a | ∃ v, Set.range v ⊆ (k : Set ℂ) ∧ D.map v = a}

def Diagram.profileSet (u : Vec d) : Set (Classes H) :=
  {a | ∃ v, SameProfile u v ∧ D.map v = a}

theorem Diagram.mem_profile (u : Vec d) : D.map u ∈ D.profileSet u := ⟨u,⟨rfl,rfl⟩,rfl⟩

theorem Diagram.profile_few (hs : distinct u ≤ 3) : D.profileSet u = {D.map u} := by
  ext a
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (D.few hv hs).symm
  rintro rfl
  exact D.mem_profile u

theorem Diagram.split_few (k : Subfield ℂ) (hs : distinct u ≤ 3) : D.map u ∈ D.split k := by
  obtain ⟨e,he⟩ := embed_blocks k u
  let g := Subtype.val ∘ e
  have h := slot_blocks (Subtype.val_injective.comp he)
  refine ⟨g ∘ slot u,?_,(D.few h.profile hs).symm⟩
  rintro _ ⟨i,rfl⟩
  exact (e (slot u i)).property

theorem Diagram.motion (k : Subfield ℂ) (hs : 4 ≤ distinct u) :
    ∃ f : k → Classes H, (∀ t, f t ∈ D.split k ∩ D.profileSet u) ∧
      ∀ a, (f ⁻¹' {a}).Finite := by
  obtain ⟨q,hk,hq,hi⟩ := split_motion k hs
  refine ⟨D.map ∘ q,fun t ↦ ⟨⟨_,hk t,rfl⟩,⟨_,(hq t).profile,rfl⟩⟩,?_⟩
  intro a
  obtain ⟨v,rfl⟩ := D.onto a
  change {t | D.map (q t) = D.map v}.Finite
  simp_rw [D.same]
  rw [Set.setOf_exists]
  refine Set.finite_iUnion fun π ↦ Set.Subsingleton.finite ?_
  intro s h₁ t h₂
  exact hi s t (images.trans h₁ (images.inverse h₂))

theorem Diagram.split_many (k : Subfield ℂ) (hs : 4 ≤ distinct u) :
    (D.split k ∩ D.profileSet u).Infinite := by
  obtain ⟨f,hf,h⟩ := D.motion k hs
  intro hn
  apply Set.infinite_univ (α := k)
  exact (hn.biUnion (fun a _ ↦ h a)).subset fun t _ ↦
    Set.mem_iUnion₂.mpr ⟨f t,hf t,rfl⟩

end FiniteHilbert.BinaryForms
