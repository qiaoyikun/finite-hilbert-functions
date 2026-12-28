import FiniteHilbert.DimensionData
import FiniteHilbert.FamilyDimensions

/-!
# Comparing corresponding orbits in two spaces of presentations

Only equal embedding dimension and equal presentation-orbit dimension
are needed. The orbit shift depends on the two Hilbert functions.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Presentation

variable {H K : HF}

theorem emb_le_rad (H : HF) : embDim H ≤ radicalDim H := by
  match H with
  | [] | [_] => exact le_rfl
  | _::n::L => exact Nat.le_add_right n L.sum

private theorem difference {n x y : ℕ} (hn : n ≤ x) (h : x ≤ y) :
    (y-n)*y = (x-n)*x + (y-x)*(x+y-n) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show n+u+v-n = u+v by omega, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
    show n+u+(n+u+v)-n = n+u+u+v by omega]
  ring

theorem offset_gap (hn : embDim H = embDim K) (hr : radicalDim H ≤ radicalDim K) :
    offset K = offset H + (radicalDim K-radicalDim H) *
      (radicalDim H+radicalDim K-embDim H) := by
  rw [offset,offset,← hn]
  exact difference (emb_le_rad H) hr

theorem shifts (hn : embDim H = embDim K) (hr : radicalDim H ≤ radicalDim K)
    {a : Classes H} {b : Classes K} (he : fiberDimension b = fiberDimension a) :
    derivations b = derivations a + embDim H * (radicalDim K-radicalDim H) ∧
    orbitDimension b = orbitDimension a + (radicalDim K-radicalDim H) *
      (radicalDim H+radicalDim K-embDim H) := by
  constructor
  · have ha : fiberDimension a + derivations a = embDim H * radicalDim H :=
      (class_dimensions a _ (lawOrbit_refl _)).2
    have hb : fiberDimension b + derivations b = embDim K * radicalDim K :=
      (class_dimensions b _ (lawOrbit_refl _)).2
    rw [he,← hn] at hb
    apply Nat.add_left_cancel (n := fiberDimension a)
    rw [hb,← add_assoc,ha,← mul_add,Nat.add_sub_of_le hr]
  rw [orbit_shift,orbit_shift,offset_gap hn hr,he,add_assoc]

theorem family_gap (hn : embDim H = embDim K) (hr : radicalDim H ≤ radicalDim K)
    {S : Set (Classes H)} {T : Set (Classes K)} (he : familyDimension T = familyDimension S) :
    lawDim (laws T) = lawDim (laws S) + natDim ((radicalDim K-radicalDim H) *
      (radicalDim H+radicalDim K-embDim H)) := by
  rw [family_shift,family_shift,offset_gap hn hr,he,natDim_add,add_assoc]

end FiniteHilbert.Presentation
