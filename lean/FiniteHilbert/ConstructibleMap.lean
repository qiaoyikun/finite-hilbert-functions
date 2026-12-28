import FiniteHilbert.SeparatedPoints

/-!
# Maps between affine spaces with constructible graph
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert

variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  {f : (ι → ℂ) → κ → ℂ} {g : (α → ℂ) → β → ℂ}

def ConstructibleMap (f : (ι → ℂ) → κ → ℂ) : Prop :=
  ConstructibleSet (Fibers.graph fun x ↦ {f x})

theorem ConstructibleMap.preimage (hf : ConstructibleMap f) {S : Set (κ → ℂ)}
    (hs : ConstructibleSet S) : ConstructibleSet (f ⁻¹' S) := by
  have ht := hs.preimage (f := fun z : ι ⊕ κ → ℂ ↦ z ∘ Sum.inr) (fun _ ↦ PolyOn.coord id _)
  unfold ConstructibleMap at hf
  convert (hf.inter ht).project using 1
  ext x
  change f x ∈ S ↔ ∃ y, y = f x ∧ y ∈ S
  simp

theorem ConstructibleMap.image (hf : ConstructibleMap f) {S : Set (ι → ℂ)}
    (hs : ConstructibleSet S) : ConstructibleSet (f '' S) := by
  have ht := hs.preimage (f := fun z : ι ⊕ κ → ℂ ↦ z ∘ Sum.inl) (fun _ ↦ PolyOn.coord id _)
  unfold ConstructibleMap at hf
  convert (hf.inter ht).image (f := fun z ↦ z ∘ Sum.inr) (fun _ ↦ PolyOn.coord id _) using 1
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨Sum.elim x (f x),⟨rfl,hx⟩,rfl⟩
  rintro ⟨z,⟨he,hx⟩,rfl⟩
  exact ⟨_,hx,Eq.symm he⟩

def parallel (f : (ι → ℂ) → κ → ℂ) (g : (α → ℂ) → β → ℂ)
    (z : ι ⊕ α → ℂ) := Sum.elim (f (z ∘ Sum.inl)) (g (z ∘ Sum.inr))

theorem ConstructibleMap.prod (hf : ConstructibleMap f) (hg : ConstructibleMap g) :
    ConstructibleMap (parallel f g) := by
  let A := (ι ⊕ α) ⊕ (κ ⊕ β)
  have h1 := Uniform.pull hf (fun (z : A → ℂ) i ↦ z (.inl (.inl i)))
    (fun z i ↦ z (.inr (.inl i))) (fun _ ↦ PolyOn.coord id _) (fun _ ↦ PolyOn.coord id _)
  have h2 := Uniform.pull hg (fun (z : A → ℂ) i ↦ z (.inl (.inr i)))
    (fun z i ↦ z (.inr (.inr i))) (fun _ ↦ PolyOn.coord id _) (fun _ ↦ PolyOn.coord id _)
  unfold ConstructibleMap
  convert h1.inter h2 using 1
  ext z
  constructor
  · intro h
    change z ∘ Sum.inr = parallel f g (z ∘ Sum.inl) at h
    exact ⟨funext fun i ↦ congrFun h (.inl i),funext fun i ↦ congrFun h (.inr i)⟩
  rintro ⟨h1,h2⟩
  apply Set.mem_singleton_iff.mpr
  funext i
  cases i with
  | inl i => exact congrFun h1 i
  | inr i => exact congrFun h2 i

end FiniteHilbert
