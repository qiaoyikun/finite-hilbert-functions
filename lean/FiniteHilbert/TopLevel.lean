import FiniteHilbert.LevelDimension
import FiniteHilbert.OrbitOpen
import FiniteHilbert.ClosureDimensions

/-!
# The open set of classes of maximal orbit dimension

For an irreducible locus the stratum of largest orbits is dense,
of full dimension. Each of its classes is maximal in the order.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Presentation

variable {H : HF}

def maxFiber (H : HF) := sSup (Set.range (fiberDimension (H := H)))
def topLevel (H : HF) := levelSet H (maxFiber H)

theorem le_maxFiber (a : Classes H) : fiberDimension a ≤ maxFiber H :=
  le_csSup (finite_levels H).bddAbove (Set.mem_range_self a)

theorem topLevel_nonempty (h : Nonempty (Classes H)) : (topLevel H).Nonempty := by
  have hs : (Set.range (fiberDimension (H := H))).Nonempty := ⟨_,Set.mem_range_self h.some⟩
  exact hs.csSup_mem (finite_levels H)

theorem topLevel_open (H : HF) : IsOpen (topLevel H) := by
  have he : topLevel H = {a : Classes H | maxFiber H ≤ fiberDimension a} := by
    ext a
    exact ⟨fun ha ↦ (show fiberDimension a = _ from ha).ge,
      fun ha ↦ le_antisymm (le_maxFiber a) ha⟩
  rw [he]
  exact Moduli.open_fiber_ge H _

theorem topLevel_maximal {a : Classes H} (ha : a ∈ topLevel H) : IsMax a := by
  intro b hb
  by_contra hn
  have ht := fiberDimension_strictMono H (lt_of_le_not_ge hb hn)
  exact ht.not_ge ((le_maxFiber b).trans_eq (show fiberDimension a = _ from ha).symm)

theorem topLevel_eq (H : HF) :
    topLevel H = Moduli.stratum H (maxFiber H + offset H) := by
  ext a
  change fiberDimension a = maxFiber H ↔ orbitDimension a = maxFiber H + offset H
  rw [orbit_shift,add_left_inj]

theorem topLevel_dense (hi : IsIrreducible (Set.univ : Set (Classes H))) :
    Dense (topLevel H) := by
  letI : IrreducibleSpace (Classes H) := (irreducibleSpace_def _).mpr hi
  exact (topLevel_open _).dense (topLevel_nonempty ⟨hi.1.choose⟩)

theorem topLevel_full (hi : IsIrreducible (Set.univ : Set (Classes H))) :
    familyDimension (topLevel H) = familyDimension (Set.univ : Set (Classes H)) := by
  rw [← familyDimension_closure,(topLevel_dense hi).closure_eq]

theorem topLevel_dim (hi : IsIrreducible (Set.univ : Set (Classes H))) {d : ℕ}
    (hd : familyDimension (Set.univ : Set (Classes H)) = natDim d) :
    lawDim (Xstratum H (maxFiber H + offset H)) = natDim (d + offset H) := by
  rw [← Moduli.laws_stratum,← topLevel_eq,family_shift,topLevel_full hi,hd,natDim_add]

theorem maxFiber_bound (hn : Nonempty (Classes H)) {d : ℕ}
    (hd : familyDimension (Set.univ : Set (Classes H)) = natDim d) :
    maxFiber H ≤ d := by
  obtain ⟨a,ha⟩ := topLevel_nonempty hn
  rw [← show fiberDimension a = maxFiber H from ha,← natDim_le_natDim,← hd,← family_singleton]
  exact idealDim_mono (Set.image_mono (Set.preimage_mono (Set.subset_univ _)))

theorem defect_bound (hn : Nonempty (Classes H)) {d : ℕ}
    (hd : familyDimension (Set.univ : Set (Classes H)) = natDim d) :
    ModalityAtLeast H (d - maxFiber H) := by
  apply modality_of_family (S := Set.univ) ⟨hn.some,Set.mem_univ _⟩
  intro a _
  rw [hd,natDim_le_natDim]
  exact (Nat.add_le_add_right (le_maxFiber a) _).trans_eq
    (Nat.add_sub_of_le (maxFiber_bound hn hd))

end FiniteHilbert.Presentation
