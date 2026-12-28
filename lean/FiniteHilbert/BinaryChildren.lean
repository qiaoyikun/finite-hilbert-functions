import FiniteHilbert.BinaryDiagramAll
import FiniteHilbert.FlagSteps

/-!
# Which classes occur immediately below a given binary algebra?
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.BinaryForms.Diagram

variable {H : HF} {d : ℕ} (D : Diagram H d)

def one := D.map (pure d)
def twoPoint (k : ℕ) := D.map (pair d k)

theorem bot (hd : 0 < d) : IsBot D.one := by
  intro x
  obtain ⟨u,rfl⟩ := D.onto x
  exact (D.order _ _).mpr (.inr (.inl (pure_count hd)))

theorem closed (hd : 0 < d) (x) : ClosedOrbit x ↔ x = D.one := by
  rw [closedOrbit_iff]
  exact ⟨fun hx ↦ (hx.eq_of_le (D.bot hd x)).symm,fun e ↦ e.symm ▸ (D.bot hd).isMin⟩

theorem one_iff (hd : 0 < d) (u) : D.map u = D.one ↔ distinct u = 1 := by
  constructor
  · intro he
    have e := D.dim u
    rw [he,one,D.dim,pure_count hd] at e
    omega
  intro hu
  exact le_antisymm ((D.order _ _).mpr (.inr (.inl hu))) (D.bot hd _)

theorem two_iff {k} (hk : Valid d k) (u) :
    D.map u = D.twoPoint k ↔ distinct u = 2 ∧ k ∈ sizes u := by
  have hp := pair_count hk
  have ho : Overlap u (pair d k) ↔ k ∈ sizes u := by simp [Overlap,pair_sizes_eq hk]
  constructor
  · intro he
    obtain ⟨σ,hσ⟩ := (D.same _ _).mp he
    exact ⟨(images.distinct_eq hσ).symm.trans ((distinct_perm _ _).trans hp),
      by rw [← images.sizes_eq hσ,sizes_perm,pair_sizes_eq hk]; simp⟩
  rintro ⟨hu,hk'⟩
  exact le_antisymm ((D.order _ _).mpr (.inr (.inr ⟨hu,(ho.mpr hk').symm⟩)))
    ((D.order _ _).mpr (.inr (.inr ⟨hp,ho.mpr hk'⟩)))

theorem two_inj : Set.InjOn D.twoPoint (Set.Icc 1 (d/2)) := by
  intro i hi j hj he
  have hm := ((D.two_iff hj (pair d i)).mp he).2
  rw [pair_sizes_eq hi,Finset.mem_singleton] at hm
  exact hm.symm

theorem arrow_two {k} (hk : Valid d k) (u) : Arrow (D.map u) (D.twoPoint k) ↔
    3 ≤ distinct u ∧ ∃ i, mult u i = k ∨ mult u i = d-k := by
  rw [twoPoint,D.arrow,pair_count hk,← size_iff hk.2]
  simp [Overlap,pair_sizes_eq hk]

theorem arrow_one (hd : 0 < d) (u) : Arrow (D.map u) D.one ↔ distinct u = 2 := by
  simp [one,D.arrow,pure_count hd]

theorem lower_labels {u : Vec d} (hu : 2 ≤ distinct u) : ↑(sizes u) ⊆ Set.Icc 1 (d/2) := by
  intro k hk
  obtain ⟨i,rfl⟩ := mem_sizes.mp hk
  have hd := distinct_le u
  exact minor_bounds (fun h ↦ by
    have := (constant_iff (by omega : 0 < d)).mp h
    omega) _

theorem children_many {u : Vec d} (hu : 3 ≤ distinct u) :
    Flags.children (D.map u) = D.twoPoint '' ↑(sizes u) := by
  ext a
  obtain ⟨v,rfl⟩ := D.onto a
  change Arrow (D.map u) (D.map v) ↔ _
  rw [D.arrow]
  constructor
  · rintro (⟨he,_⟩|⟨_,hv,k,hk,hk'⟩)
    · omega
    have ha : Valid d k := lower_labels (u := u) (by omega) hk
    exact ⟨k,hk,((D.two_iff ha v).mpr ⟨hv,hk'⟩).symm⟩
  rintro ⟨k,hk,he⟩
  have ha : Valid d k := lower_labels (u := u) (by omega) hk
  obtain ⟨hv,hv'⟩ := (D.two_iff ha v).mp he.symm
  exact .inr ⟨hu,hv,k,hk,hv'⟩

theorem child_count {u : Vec d} (hu : 3 ≤ distinct u) :
    (Flags.children (D.map u)).ncard = (sizes u).card := by
  rw [D.children_many hu,Set.ncard_image_of_injOn
    (D.two_inj.mono (lower_labels (u := u) (by omega)))]
  simp

end FiniteHilbert.BinaryForms.Diagram
