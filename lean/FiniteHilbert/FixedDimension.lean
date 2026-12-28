import FiniteHilbert.TableSpectrum
import FiniteHilbert.LawPatches

/-!
# Dimension of a family stable over a subfield

All members may be unmarked. There is no equidimensionality
assumption on their orbits. The upper bound on each count plus
orbit dimension holds even when the base is uncountable.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {k : Subfield ℂ} {H : HF} {S : Set (Classes H)}
  {a : Classes H}

theorem FixedFamily.table_bound (h : FixedFamily k ∅ S) (hc : Constructible S)
    (ha : a ∈ S) :
    natDim (tableMax k a) ≤ lawDim (Presentation.laws S) := by
  let j := orbitDimension a
  let U := S ∩ Moduli.stratum H j
  let V := lawCoordinates '' Presentation.laws U
  have hb : FixedFamily k ∅ U := fun σ hσ b he ↦
    ⟨h σ hσ b he.1,(hσ.dimension b).trans he.2⟩
  have hu : ConstructibleSet V := hc.inter (constructible_stratum H j)
  have hrel (x : Table H) (hx : x ∈ V) :
      rel (radicalDim H) x ⊆ V ∧ affineDim (rel (radicalDim H) x) = natDim j := by
    obtain ⟨b,hb,he⟩ := (tables_iff U x).mp hx
    rw [rel_table k (encodes_iff_tables.mp he),table_dim]
    exact ⟨fun y hy ↦ ((encodes_iff_tables.mpr hy).mem_iff U).mpr hb,congrArg natDim hb.2⟩
  have hx := ((encodes_rep a).mem_iff U).mpr (show a ∈ U from ⟨ha,rfl⟩)
  obtain ⟨y,hy,hd,_⟩ := (law_invariant k _).least_rank hu hb.stable
    (fun x h ↦ (hrel x h).1) (fun x h ↦ (hrel x h).2) hx
  have hy' : y ∈ tablesOf a := hy
  have hv : V ⊆ lawCoordinates '' Presentation.laws S := by
    intro z hz
    obtain ⟨b,hb,he⟩ := (tables_iff U z).mp hz
    exact (he.mem_iff _).mpr hb.1
  rw [tableMax,Nat.add_comm]
  exact (natDim_le_natDim.mpr (Nat.add_le_add_left (count_le_table k hy') j)).trans
    (hd.trans (affineDim_mono hv))

variable [Countable k]

theorem FixedFamily.dim_iff (h : FixedFamily k ∅ S) (hc : Constructible S) (n : ℕ) :
    natDim n ≤ lawDim (Presentation.laws S) ↔ ∃ a ∈ S, n ≤ tableMax k a := by
  constructor
  · intro hn
    obtain ⟨x,hx,he⟩ := (h.stable.dimension hc n).mp hn
    obtain ⟨a,ha,hm⟩ := (tables_iff _ _).mp hx
    exact ⟨a,ha,(tableMax_isGreatest k a).2 (show n ∈ _ from
      ⟨x,encodes_iff_tables.mp hm,he⟩)⟩
  rintro ⟨a,ha,hn⟩
  exact (natDim_le_natDim.mpr hn).trans (h.table_bound hc ha)

theorem FixedFamily.dim_eq (h : FixedFamily k ∅ S) (hc : Constructible S) (hn : S.Nonempty) :
    ∃ a ∈ S, lawDim (Presentation.laws S) = natDim (tableMax k a) ∧
      ∀ b ∈ S, tableMax k b ≤ tableMax k a := by
  obtain ⟨j,hj⟩ := lawDim_eq_nat (laws_nonempty hn)
  obtain ⟨b,hb,he⟩ := (h.dim_iff hc j).mp hj.ge
  have heq := le_antisymm (hj.le.trans (natDim_le_natDim.mpr he)) (h.table_bound hc hb)
  exact ⟨b,hb,heq,fun c h' ↦ natDim_le_natDim.mp ((h.table_bound hc h').trans_eq heq)⟩

end FiniteHilbert.Parameters
