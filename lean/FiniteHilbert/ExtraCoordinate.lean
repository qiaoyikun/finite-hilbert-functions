import FiniteHilbert.ScalarSelection
import FiniteHilbert.ConstructibleMap
import FiniteHilbert.RationalRows

/-!
# Separating finite fibres with one extra coordinate

Keep all the original values and add one rational linear form.
Its coefficients depend only on the original values through a
finite constructible partition.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters FiniteHilbert.Projection
namespace FiniteHilbert.Codes

variable {ι κ : Type} [Fintype ι] {S : Set (ι → ℂ)} {f : (ι → ℂ) → κ → ℂ}
  {k : Subfield ℂ}

def fibre (S : Set (ι → ℂ)) (f : (ι → ℂ) → κ → ℂ) (u : κ → ℂ) := {x ∈ S | f x = u}

def extend (hf : FiniteFibres f S) (x : ι → ℂ) : κ ⊕ Unit → ℂ :=
  Line.join (f x) (linear (first (hf (f x))) x)

theorem extend_left (hf : FiniteFibres f S) (x : ι → ℂ) :
    extend hf x ∘ Sum.inl = f x := rfl

theorem extend_injective (hf : FiniteFibres f S) : Set.InjOn (extend hf) S := by
  intro x hx y hy he
  have hxy : f x = f y := funext fun i ↦ congrFun he (.inl i)
  have hh : linear (first (hf (f x))) x = linear (first (hf (f y))) y :=
    congrFun he (.inr ())
  rw [hxy] at hh
  exact first_injective (hf (f y)) ⟨hx,hxy⟩ ⟨hy,rfl⟩ hh

omit [Fintype ι] in
theorem fibre_stable (hs : Stable k ∅ S)
    (h : ∀ σ, Fixes k ∅ σ → ∀ x, f (σ ∘ x) = σ ∘ f x) :
    Stable k ∅ (Fibers.graph (fibre S f)) := by
  rintro σ hσ z ⟨hz,he⟩
  refine ⟨hs σ hσ _ hz,?_⟩
  change f (σ ∘ z ∘ Sum.inr) = σ ∘ z ∘ Sum.inl
  rw [h σ hσ,he]

theorem extend_twist (hf : FiniteFibres f S) (hs : Stable k ∅ S)
    (h : ∀ σ, Fixes k ∅ σ → ∀ x, f (σ ∘ x) = σ ∘ f x)
    (σ : ℂ ≃+* ℂ) (hσ : Fixes k ∅ σ) (x : ι → ℂ) :
    extend hf (σ ∘ x) = σ ∘ extend hf x := by
  have he := first_conjugate (fibre_stable hs h) hf hσ (f x)
  funext i
  rcases i with i|⟨⟩
  · exact congrFun (h σ hσ x) i
  change linear (first (hf (f (σ ∘ x)))) (σ ∘ x) = σ (linear (first (hf (f x))) x)
  rw [(congrArg (fun u ↦ first (hf u)) (h σ hσ x)).trans he,linear_map]

variable [Fintype κ]

theorem fibre_graph (hs : ConstructibleSet S) (h : ConstructibleMap f) :
    ConstructibleSet (Fibers.graph (fibre S f)) := by
  have he : fibre S f = Fibers.reverse (fun x ↦ {f x}) S :=
    funext fun _ ↦ Set.ext fun _ ↦ and_congr_right fun _ ↦ eq_comm
  rw [he]
  exact Fibers.reverse_def h hs

theorem extend_graph (hs : ConstructibleSet S) (h : ConstructibleMap f) (hf : FiniteFibres f S) :
    ConstructibleMap (extend hf) := by
  let I := ι ⊕ (κ ⊕ Unit)
  let x (z : I → ℂ) := z ∘ Sum.inl
  let u (z : I → ℂ) (i : κ) := z (.inr (.inl i))
  have hx (i) : PolyOn id (fun z ↦ x z i) := PolyOn.coord id _
  have hu (i) : PolyOn id (fun z ↦ u z i) := PolyOn.coord id _
  have hg := fibre_graph hs h
  obtain ⟨N,hN⟩ := first_uniform hg hf
  have hp (a : Fin (N+1)) := ((first_def hg hf a.val).preimage (f := u) hu).inter
    (constructible_eq (PolyOn.coord id (Sum.inr (Sum.inr ()) : I)) (linear_poly hx a.val))
  unfold ConstructibleMap
  convert (Uniform.pull h x u hx hu).inter (constructible_iUnion hp) using 1
  ext z
  rw [Set.mem_inter_iff,Set.mem_iUnion]
  constructor
  · intro he
    change z ∘ Sum.inr = extend hf (x z) at he
    have hl : u z = f (x z) := funext fun i ↦ congrFun he (.inl i)
    refine ⟨hl,⟨_,Nat.lt_succ_of_le (hN (f (x z)))⟩,?_,congrFun he (.inr ())⟩
    change first (hf (u z)) = first (hf (f (x z)))
    rw [hl]
  rintro ⟨he,a,hn,hv⟩
  change u z = f (x z) at he
  change first (hf (u z)) = a.val at hn
  rw [he] at hn
  change z ∘ Sum.inr = extend hf (x z)
  funext i
  rcases i with i|⟨⟩
  · exact congrFun he i
  change z (.inr (.inr ())) = linear (first (hf (f (x z)))) (x z)
  rw [hn]
  exact hv

end FiniteHilbert.Codes
