import FiniteHilbert.ConstructibleMap
import FiniteHilbert.AffineSizes

/-!
# Composition and finite constructible partitions for affine maps
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  {f : (ι → ℂ) → κ → ℂ} {g : (κ → ℂ) → τ → ℂ}

theorem ConstructibleMap.comp (hg : ConstructibleMap g) (hf : ConstructibleMap f) :
    ConstructibleMap (g ∘ f) := by
  let I := (ι ⊕ τ) ⊕ κ
  let x (z : I → ℂ) (i : ι) := z (.inl (.inl i))
  let y (z : I → ℂ) := z ∘ Sum.inr
  let w (z : I → ℂ) (j : τ) := z (.inl (.inr j))
  have h₁ := Uniform.pull hf x y (fun _ ↦ PolyOn.coord id _) (fun _ ↦ PolyOn.coord id _)
  have h₂ := Uniform.pull hg y w (fun _ ↦ PolyOn.coord id _) (fun _ ↦ PolyOn.coord id _)
  unfold ConstructibleMap
  convert (h₁.inter h₂).project using 1
  ext z
  change z ∘ Sum.inr = g (f (z ∘ Sum.inl)) ↔
    ∃ t, t = f (z ∘ Sum.inl) ∧ z ∘ Sum.inr = g t
  simp

omit [Fintype ι] [Fintype κ] in
theorem poly_apply {Ω : Type} {x : Ω → κ → ℂ} {y : Ω → ι → ℂ} {u : (ι → ℂ) → ℂ}
    (h : PolyOn id u) (hy : ∀ j, PolyOn x (fun z ↦ y z j)) :
    PolyOn x (fun z ↦ u (y z)) := by
  obtain ⟨p,hp⟩ := h
  exact (PolyOn.eval hy p).congr fun z ↦ (hp (y z)).symm

omit [Fintype ι] in
theorem ConstructibleMap.of_poly (h : ∀ i, PolyOn id (fun x ↦ f x i)) :
    ConstructibleMap f := by
  unfold ConstructibleMap
  convert constructible_iInter (fun i : κ ↦ constructible_eq
    (PolyOn.coord (id : (ι ⊕ κ → ℂ) → _) (.inr i))
    (poly_apply (h i) (y := fun z : ι ⊕ κ → ℂ ↦ z ∘ Sum.inl)
      (fun j ↦ PolyOn.coord id (Sum.inl j : ι ⊕ κ)))) using 1
  ext z
  rw [Set.mem_iInter]
  exact funext_iff

omit [Fintype κ] in
theorem ConstructibleMap.by_cases {J : Type} [Finite J]
    (p : (ι → ℂ) → J) (hp : ∀ i, ConstructibleSet {x | p x = i})
    (u : J → (ι → ℂ) → κ → ℂ) (hu : ∀ i, ConstructibleMap (u i)) :
    ConstructibleMap (fun x ↦ u (p x) x) := by
  have hv (i) := ((hp i).preimage (f := fun z : ι ⊕ κ → ℂ ↦ z ∘ Sum.inl)
    (fun _ ↦ PolyOn.coord id _)).inter (hu i)
  unfold ConstructibleMap
  convert constructible_iUnion hv using 1
  ext z
  rw [Set.mem_iUnion]
  exact ⟨fun h ↦ ⟨_,rfl,h⟩,by rintro ⟨i,hi,h⟩; change p (z ∘ Sum.inl) = i at hi; subst i; exact h⟩

end FiniteHilbert
