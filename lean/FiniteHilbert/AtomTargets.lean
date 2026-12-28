import FiniteHilbert.ExactLocus
import FiniteHilbert.AtomAction

/-!
# Exact neighbourhoods as an invariant of the unlabelled order
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Common
open scoped Classical

variable {d i j a b : ℕ}
open Presentation Parameters Descent
variable {H G : HF} {D : Diagram H d} {E : Diagram G d}
variable {k K : Subfield ℂ} {S : Set (Classes H)} {T : Set (Classes G)}
variable (h : FieldVertices D k S) (g : FieldVertices E K T)
variable (q : S ≃o T) {J : Finset ℕ}

def hits (x : S) (i : ℕ) : Prop := ∃ hi : Valid d i, Arrow x (atom h hi)

theorem hits_iff {x : S} {u : Vec d} (hx : x.val = D.map u) :
    hits h x i ↔ 3 ≤ distinct u ∧ i ∈ sizes u := by
  have f (hi : Valid d i) :
      Arrow x (atom h hi) ↔ 3 ≤ distinct u ∧ i ∈ sizes u := by
    have hd : 0 < d := by unfold Valid at hi; omega
    rw [D.induced_arrow hd h.split,hx]
    exact arrow_iff D hi
  exact ⟨fun ⟨hi,ha⟩ ↦ (f hi).mp ha,fun ha ↦
    ⟨Exact.valid_sizes ha.1 i ha.2,(f _).mpr ha⟩⟩

def exactSet (J : Finset ℕ) : Set S :=
  {x | (∃ i, hits h x i) ∧ ∀ i, hits h x i ↔ i ∈ J}

theorem exact_iff (x : S) :
    x ∈ exactSet h J ↔ x.val ∈ Exact.sources D J := by
  obtain ⟨u,hu⟩ := D.onto x.val
  rw [← hu,Exact.map_mem]
  simp only [exactSet,Set.mem_setOf_eq,hits_iff h hu.symm]
  constructor
  · rintro ⟨⟨i,hs,_⟩,hj⟩
    exact ⟨hs,Finset.ext fun j ↦ (and_iff_right hs).symm.trans (hj j)⟩
  rintro ⟨hs,rfl⟩
  have hd : 0 < d := by have := distinct_le u; omega
  exact ⟨⟨_,hs,mem_sizes.mpr ⟨⟨0,hd⟩,rfl⟩⟩, fun _ ↦ and_iff_right hs⟩

def exactEquiv (J : Finset ℕ) : ↥(exactSet h J) ≃ ↥(Exact.sources D J ∩ S) :=
  restrictEquiv (p := fun x ↦ x ∈ Exact.sources D J)
    (q := fun x ↦ x ∈ exactSet h J) (fun x ↦ exact_iff h x)

theorem hits_map (x : S) (i : ℕ) :
    hits g (q x) (index h g q i) ↔ hits h x i := by
  by_cases hi : Valid d i
  · have he : Arrow (q x) (atom g (index_valid h g q hi)) ↔ Arrow x (atom h hi) := by
      rw [← map_atom]
      exact apply_covBy_apply_iff q
    exact ⟨fun ⟨_,ha⟩ ↦ ⟨hi,he.mp ha⟩, fun ⟨_,ha⟩ ↦ ⟨_,he.mpr ha⟩⟩
  simp [index,hi,hits]

theorem exact_map (x : S) :
    q x ∈ exactSet g (J.image (index h g q)) ↔ x ∈ exactSet h J := by
  have he : Function.Surjective (index h g q) := (action h g q).surjective
  constructor
  · rintro ⟨⟨t,ht⟩,hh⟩
    obtain ⟨i,rfl⟩ := he t
    refine ⟨⟨i,(hits_map h g q x i).mp ht⟩,fun j ↦ ?_⟩
    rw [← hits_map h g q x j,hh]
    simp [Finset.mem_image,(index_inj h g q).eq_iff]
  rintro ⟨⟨i,hi⟩,hh⟩
  refine ⟨⟨_,(hits_map h g q x i).mpr hi⟩,fun t ↦ ?_⟩
  obtain ⟨j,rfl⟩ := he t
  rw [hits_map h g q,hh]
  simp [Finset.mem_image,(index_inj h g q).eq_iff]

def onExact (J : Finset ℕ) :
    ↥(exactSet h J) ≃ ↥(exactSet g (J.image (index h g q))) :=
  q.toEquiv.subtypeEquiv fun x ↦ (exact_map h g q x).symm

end FiniteHilbert.BinaryForms.Common
