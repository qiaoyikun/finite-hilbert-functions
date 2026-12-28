import FiniteHilbert.LinearFamily
import FiniteHilbert.ConstructibleColumns
import FiniteHilbert.ConstructibleCompact

/-!
# A finite constructible cover with prescribed leading monomials

The coefficient functions supplied by the auxiliary variables keep
the rank constant in every degree. On a patch one need only require
the marked generators to remain marked.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Uniform

variable {T I J : Type} [Fintype I] [Fintype J] (F : Maps T I J)

def realized (F : Maps T I J) :=
  {G : Finset (Index I J → ℕ) | ∃ x, Generates (values F x) G}

def patch (G : Finset (Index I J → ℕ)) :=
  {x | ∀ g ∈ G, Marked (values F x) g}

theorem patch_iff {G : Finset (Index I J → ℕ)} (hG : G ∈ realized F) (x : I → ℂ) :
    x ∈ patch F G ↔ Generates (values F x) G := by
  obtain ⟨y,hy⟩ := hG
  exact ⟨hy.transfer (span_values F y x),fun h ↦ h.1⟩

theorem constructible_patch (G : Finset (Index I J → ℕ)) :
    ConstructibleSet (patch F G) := by
  refine constructible_finite_all (s := G) (P := fun x g ↦ Marked (values F x) g)
    fun g _ ↦ ?_
  exact constructible_marked (Pi.evalAlgHom ℂ (fun _ : T ↦ ℂ))
    (fun _ _ h ↦ funext h) (values F) (values_poly F) g

theorem finite_patches :
    ∃ S : Finset (realized F), ∀ x, ∃ G ∈ S, x ∈ patch F G.val := by
  apply finite_cover (U := fun G : realized F ↦ patch F G.val)
    (fun G ↦ constructible_patch F G.val)
  intro x
  obtain ⟨G,hG⟩ := generators (values F x)
  exact ⟨⟨G,x,hG⟩,hG.1⟩

def evaluate : Option T → ((T → ℂ) × ℂ) →ₐ[ℂ] ℂ
  | none => AlgHom.snd ℂ (T → ℂ) ℂ
  | some t => (Pi.evalAlgHom ℂ (fun _ : T ↦ ℂ) t).comp (AlgHom.fst ℂ (T → ℂ) ℂ)

theorem evaluate_ext (x y : (T → ℂ) × ℂ) (h : ∀ t, evaluate t x = evaluate t y) :
    x = y := Prod.ext (funext fun t ↦ h (some t)) (h none)

omit [Fintype J] in
theorem joined_poly (t : Option T) (i : Index I J) :
    PolyOn id (fun z : I ⊕ J → ℂ ↦ evaluate t (joined F (z ∘ Sum.inl) (z ∘ Sum.inr) i)) := by
  cases t with
  | none =>
    rcases i with _|_|j
    · exact PolyOn.const id _
    · exact PolyOn.const id _
    exact PolyOn.coord id (Sum.inr j : I ⊕ J)
  | some t =>
    obtain ⟨p,hp⟩ := values_poly F t i
    refine (PolyOn.eval (y := fun z : I ⊕ J → ℂ ↦ z ∘ Sum.inl)
      (x := id) (fun _ ↦ PolyOn.coord id _) p).congr fun z ↦ ?_
    rw [← show values F (z ∘ Sum.inl) i t =
      MvPolynomial.eval (z ∘ Sum.inl) p from hp _]
    rcases i with _|_|_ <;> rfl

theorem constructible_passes (G : Finset (Index I J → ℕ)) :
    ConstructibleSet {z : I ⊕ J → ℂ | Passes (joined F (z ∘ Sum.inl) (z ∘ Sum.inr)) G} := by
  unfold Passes
  apply constructible_finite_all
  intro g _
  by_cases hg : aux g = 0
  · simp only [hg,true_implies]
    exact constructible_marked evaluate evaluate_ext
      (fun z : I ⊕ J → ℂ ↦ joined F (z ∘ Sum.inl) (z ∘ Sum.inr)) (joined_poly F) g
  simpa only [hg,false_implies,Set.setOf_true] using
    (constructible_univ (ι := I ⊕ J))


open MvPolynomial

/-- The graph of membership in the closure of each individual image.
The family of linear maps need not be algebraic in t. -/
theorem constructible_closure :
    ConstructibleSet {z : I ⊕ J → ℂ | z ∘ Sum.inr ∈ zeroLocus
      (vanishingIdeal (Set.range (fun t ↦ F t (z ∘ Sum.inl))))} := by
  obtain ⟨S,hS⟩ := finite_patches F
  let P (z : I ⊕ J → ℂ) (G : realized F) :=
    z ∘ Sum.inl ∈ patch F G.val ∧ Passes (joined F (z ∘ Sum.inl) (z ∘ Sum.inr)) G.val
  have hp (G : realized F) : ConstructibleSet {z | P z G} :=
    ((constructible_patch F G.val).preimage (f := fun z : I ⊕ J → ℂ ↦ z ∘ Sum.inl)
      (fun _ ↦ PolyOn.coord id _)).inter (constructible_passes F G.val)
  convert constructible_finite_some (s := S) (P := P) (fun G _ ↦ hp G) using 1
  ext z
  constructor
  · intro h
    obtain ⟨G,hG,hp⟩ := hS (z ∘ Sum.inl)
    exact ⟨G,hG,hp,(test_closure F ((patch_iff F G.property _).mp hp) _).mpr h⟩
  rintro ⟨G,_,hG,hy⟩
  exact (test_closure F ((patch_iff F G.property _).mp hG) _).mp hy

end FiniteHilbert.Uniform
