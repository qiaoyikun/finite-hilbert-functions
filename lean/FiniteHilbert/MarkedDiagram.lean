import FiniteHilbert.MarkedRecover
import FiniteHilbert.BinaryDiagramAll

/-! Complete tests on either diagram. Keep only marks of the chosen multiplicities. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms.Marked

variable {d : ℕ} {u v : Vec d} {a b : ℂ} {p q : ℂ[X]}

open scoped Classical
variable {H : HF}

def vectors (u : Vec d) (P : ℕ → Prop) : Finset (Vec (d+1)) :=
  (Finset.univ.filter fun i ↦ P (mult u i)).image (vector u)

theorem mem_vectors {x : Vec (d+1)} {P : ℕ → Prop} :
    x ∈ vectors u P ↔ ∃ i, P (mult u i) ∧ vector u i = x := by
  simp [vectors]

theorem compare (D : Diagram H d) (i : Fin d) :
    D.map u = D.map v ↔ ∃ j, vector u i = vector v j := by
  rw [D.same]
  constructor
  · rintro ⟨σ,h⟩
    exact ⟨σ i,vector_match σ h i⟩
  rintro ⟨j,h⟩
  obtain ⟨σ,hs,_⟩ := same_vector.mp h
  exact ⟨σ,hs⟩

theorem occurs (D : Diagram H d) {P : ℕ → Prop} {i : Fin d} (hi : P (mult u i)) :
    vector u i ∈ vectors v P ↔ D.map u = D.map v := by
  rw [mem_vectors,compare D i]
  constructor
  · exact fun ⟨j,_,h⟩ ↦ ⟨j,h.symm⟩
  rintro ⟨j,h⟩
  exact ⟨j,(same_mult h) ▸ hi,h.symm⟩

theorem subset (D : Diagram H d) (P : ℕ → Prop) (h : D.map u = D.map v) :
    vectors u P ⊆ vectors v P := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_vectors.mp hx
  exact (occurs D hi).mpr h

theorem invariant (D : Diagram H d) (P : ℕ → Prop) (h : D.map u = D.map v) :
    vectors u P = vectors v P :=
  Finset.Subset.antisymm (subset D P h) (subset D P h.symm)

theorem complete (D : Diagram H d) {P : ℕ → Prop} (hn : (vectors u P).Nonempty) :
    D.map u = D.map v ↔ vectors u P = vectors v P := by
  refine ⟨invariant D P,fun h ↦ ?_⟩
  obtain ⟨x,hx⟩ := hn
  obtain ⟨i,hi,rfl⟩ := mem_vectors.mp hx
  exact (occurs D hi).mp (h ▸ hx : vector u i ∈ vectors v P)

theorem intersection (D : Diagram H d) {P : ℕ → Prop} (hn : (vectors u P).Nonempty) :
    D.map u = D.map v ↔ (vectors u P ∩ vectors v P).Nonempty := by
  rw [complete D hn]
  refine ⟨fun h ↦ by rwa [← h,Finset.inter_self],?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨hu,hv⟩ := Finset.mem_inter.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_vectors.mp hu
  exact invariant D P ((occurs D hi).mp hv)

theorem all_nonempty (hd : 0 < d) (u : Vec d) : (vectors u (fun _ ↦ True)).Nonempty :=
  ⟨_,mem_vectors.mpr ⟨⟨0,hd⟩,trivial,rfl⟩⟩

end FiniteHilbert.BinaryForms.Marked
