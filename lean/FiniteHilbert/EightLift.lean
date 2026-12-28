import FiniteHilbert.EightIndependent
import FiniteHilbert.PolySums

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Eight

variable {e m : ℕ} (B : Frame e m) {D E : Coeff}

structure PolyCoeff (S : Law m → Coeff) : Prop where
  p : PolyOn lawCoordinates (fun z ↦ (S z).p)
  q : PolyOn lawCoordinates (fun z ↦ (S z).q)
  r : PolyOn lawCoordinates (fun z ↦ (S z).r)
  a : PolyOn lawCoordinates (fun z ↦ (S z).a)
  b : PolyOn lawCoordinates (fun z ↦ (S z).b)
  k : PolyOn lawCoordinates (fun z ↦ (S z).k)
  c : PolyOn lawCoordinates (fun z ↦ (S z).c)
  d : PolyOn lawCoordinates (fun z ↦ (S z).d)
  j : PolyOn lawCoordinates (fun z ↦ (S z).j)

theorem cols_poly (u v : Vec m) (w : Vec 15) :
    PolyVector (fun z ↦ cols z u v w) := by
  have hu := PolyVector.const u
  have hv := PolyVector.const v
  simp only [cols_apply,rhs,unpack,small]
  repeat' first
    | apply PolyVector.add
    | apply PolyVector.sub
    | apply PolyVector.scale
    | apply PolyVector.mul
    | exact hu
    | exact hv

theorem rescale_poly {f : Law m → Vec 15}
    (h : ∀ i, PolyOn lawCoordinates (fun z ↦ f z i)) : PolyCoeff (fun z ↦ rescale (f z)) := by
  exact ⟨(h 9).mul (h 0),((h 9).pow 3).mul (h 1),((h 9).pow 5).mul (h 2),
    ((h 9).pow 5).mul (h 3),((h 9).pow 3).mul (h 4),(h 9).mul (h 5),
    ((h 9).pow 5).mul (h 6),((h 9).pow 3).mul (h 7),(h 9).mul (h 8)⟩

def Seen (B : Frame e m) (D E : Coeff) :=
  PureCube E ∨ ∃ t u v, Normal B D (center E t) u v

theorem move_columns (he : 3 ≤ e) (hD : Marked D) {z : Law m} (hz : z ∈ lawOrbit (law B D))
    {x y : Vec m} {w : Vec 15} (hw : w 9 ≠ 0)
    (hs : Function.Surjective (cols z x y)) (hk : cols z x y w = 0) :
    Seen B D (rescale w) := by
  obtain ⟨T,hT⟩ := hz
  obtain ⟨u,rfl⟩ := T.surjective x
  obtain ⟨v,rfl⟩ := T.surjective y
  have hh : Function.Surjective (cols (law B D) u v) := by
    intro x
    obtain ⟨a,ha⟩ := hs (T x)
    exact ⟨a,T.injective ((map_cols hT _ _ _).trans ha)⟩
  have hc : cols (law B D) u v w = 0 := T.injective (by rw [map_cols hT,hk,map_zero])
  obtain ⟨t,ht⟩ := center_rel B he (rescale_rel B he hh hc) (rescale_det B he hh hw) hD
  exact .inr ⟨t,_,_,ht⟩

/-- A polynomial choice of cubic relation. Outside the chart every coefficient
is zero, which satisfies all the required closed conditions. -/
theorem lift (he : 3 ≤ e) (hu : e ≤ 5) (hD : Marked D) (E : Coeff) :
    ∃ S : Law m → Coeff, PolyCoeff S ∧ S (law B E) = E ∧
      ∀ z ∈ lawOrbit (law B D), Seen B D (S z) := by
  let x := M B 1 0
  let y := M B 0 1
  obtain ⟨Q,hQ,hid,h⟩ := move_surjective_kernel (x := lawCoordinates) (fun z ↦ cols z x y)
    (cols_poly x y) (law B E) (cols_surj B E hu)
  let f := fun z ↦ Q z (pack E)
  have hp (i : Fin 15) : PolyOn lawCoordinates (fun z ↦ f z i) :=
    hQ (pack E) (LinearMap.proj i)
  refine ⟨fun z ↦ rescale (f z),rescale_poly hp,?_,?_⟩
  · have heq : f (law B E) = pack E := hid _ (cols_zero B E)
    exact (congrArg rescale heq).trans (rescale_pack E)
  intro z hz
  by_cases hw : f z 9 = 0
  · left
    simp [rescale,hw,PureCube,Flat,Marked]
  rcases h z with h|⟨hs,hk⟩
  · exact (hw (by simp [f,h])).elim
  exact move_columns B he hD hz hw hs (hk _)

end FiniteHilbert.Eight
