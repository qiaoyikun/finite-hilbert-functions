import FiniteHilbert.IsomSpace
import HilbertModality.LawLocus
import HilbertModality.FiberInduction
import HilbertModality.FiberDimension

/-!
# The two projections of the isomorphism incidence

Over an orbit point we see the isomorphism matrices. Over an
invertible matrix we see just its transported product.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.LawIsom

variable {d : ℕ}
open Fibers

def incidence (b : Law d) : Relation (LawIndex d) (Coeff d) :=
  fun z ↦ space b (lawOfCoordinates z)

def targets (b : Law d) : Set (LawIndex d → ℂ) := lawCoordinates '' lawOrbit b

theorem incidence_graph (b : Law d) : ConstructibleSet (graph (incidence b)) := by
  let X := fun z : LawIndex d ⊕ Coeff d → ℂ ↦ z ∘ Sum.inr
  let C := fun z : LawIndex d ⊕ Coeff d → ℂ ↦ lawOfCoordinates (z ∘ Sum.inl)
  have hx (i) : PolyOn id (fun z ↦ X z i) := PolyOn.coord id _
  have hc (i) : PolyOn id (fun z ↦ lawCoordinates (C z) i) := by
    simp only [C,lawCoordinates_lawOfCoordinates]
    exact PolyOn.coord id _
  exact ((constructible_gl d).preimage hx).inter (homs_equations b hx hc).constructible

theorem targets_iff (b : Law d) (z : LawIndex d → ℂ) :
    z ∈ targets b ↔ (incidence b z).Nonempty := by
  rw [incidence, nonempty_iff]
  constructor
  · rintro ⟨c,h,rfl⟩
    rwa [lawOfCoordinates_lawCoordinates]
  exact fun h ↦ ⟨_,h,lawCoordinates_lawOfCoordinates _⟩

theorem targets_constructible (b : Law d) : ConstructibleSet (targets b) := by
  convert (incidence_graph b).project using 1
  ext z
  rw [targets_iff]
  simp [graph,Set.Nonempty,Function.comp_def]

theorem targets_nonempty (b : Law d) : (targets b).Nonempty :=
  ⟨_,_,lawOrbit_refl _,rfl⟩

theorem reverse_singleton (b : Law d) {x : Entries d} (hx : x ∈ gl d) :
    reverse (incidence b) (targets b) x =
      {lawCoordinates (transport (equiv hx) b)} := by
  let q := equiv hx
  ext z
  constructor
  · rintro ⟨⟨c,_,rfl⟩,h⟩
    rw [incidence,lawOfCoordinates_lawCoordinates] at h
    have hm : ∀ u v, q (b u v) = c (q u) (q v) := h.2
    have he : c = transport q b := by
      apply LinearMap.ext
      intro u
      apply LinearMap.ext
      intro v
      rw [transport_apply,hm,q.apply_symm_apply,q.apply_symm_apply]
    exact congrArg lawCoordinates he
  rintro (rfl : z = _)
  refine ⟨⟨_,transport_mem q b,rfl⟩,?_⟩
  rw [incidence,lawOfCoordinates_lawCoordinates]
  refine ⟨hx,fun u v ↦ ?_⟩
  change q (b u v) = transport q b (q u) (q v)
  rw [transport_apply,q.symm_apply_apply,q.symm_apply_apply]

theorem incidence_dim (b : Law d) :
    affineDim (overSet (incidence b) (targets b)) = natDim (d^2) := by
  have h : ∀ z ∈ targets b, incidence b z ⊆ gl d := fun _ _ _ h ↦ h.1
  rw [reverse_dim h]
  have hd := decomposition _ (reverse_def (incidence_graph b) (targets_constructible b))
  have he : ∀ x ∈ gl d, affineDim (reverse (incidence b) (targets b) x) = natDim 0 :=
    fun _ hx ↦ (congrArg affineDim (reverse_singleton b hx)).trans (affineDim_singleton _)
  rw [hd.dimension (gl_nonempty d) he,gl_dim,← natDim_add,Nat.add_zero]

theorem orbit_stabilizer (b : Law d) :
    lawDim (lawOrbit b) + affineDim (stabilizer b) = natDim (d^2) := by
  obtain ⟨n,hn⟩ := affine_nat (stabilizer_nonempty b)
  have hd := decomposition _ (incidence_graph b)
  have he : ∀ z ∈ targets b, affineDim (incidence b z) = natDim n := by
    rintro _ ⟨c,h,rfl⟩
    rw [incidence,lawOfCoordinates_lawCoordinates,space_dim h,hn]
  rw [hn, ← incidence_dim b,hd.dimension (targets_nonempty b) he]
  rfl

end FiniteHilbert.LawIsom
