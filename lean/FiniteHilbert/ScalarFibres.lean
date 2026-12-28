import FiniteHilbert.ScalarProfiles

/-! Restrict the binary profile bijections to the homogenized
classes. A nonempty profile pulls back in full, and the extra
profile at zero contributes a single class. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.LongScalar
open scoped Classical
open BinaryForms BinaryForms.Marked Parameters Descent
variable {n e f : ℕ} (he : n+2 < e) {k L : Subfield ℂ}
variable {a b : Space n e}

namespace Projection

variable {p : Profiles (deg n)} {x : Space n e} {y : Space n f} (hf : n+2 < f)
open Presentation

abbrev Fibre (he : n+2 < e) (k : Subfield ℂ) (p : Option (Profiles (deg n))) :=
  {x : vertices k n e // key he x.val = p}

abbrev BinaryFibre (k : Subfield ℂ) (p : Profiles (deg n)) :=
  {y : BinaryForms.models k (relations (deg n)) //
    profileOn (target n) _ y = p}

def nonzero (x : Fibre he k (some p)) : Punctured he :=
  ⟨x.val.val,fun h ↦ Option.noConfusion ((key_none he |>.mpr h).symm.trans x.property)⟩

def push (x : Fibre he k (some p)) : BinaryFibre k p :=
  ⟨⟨map he (nonzero he x),(model he k _).mp x.val.property⟩,
    Option.some.inj ((key_val he (nonzero he x)).symm.trans x.property)⟩

theorem push_bijective (k : Subfield ℂ) (h : ∃ a, key he a = some p) :
    Function.Bijective (push he (k := k) (p := p)) := by
  constructor
  · intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun t : Punctured he ↦ t.val)
      (injective he (congrArg (fun z ↦ z.val.val) h))))
  intro y
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,rfl,hb'⟩ := (key_some he).mp ha
  obtain ⟨x,hx⟩ := range_of_key (target n) he (hn n) (A := map he b) (B := y.val.val)
    (hb'.trans y.property.symm) (Set.mem_range_self b)
  change map he x = y.val.val at hx
  have hx' : x.val ∈ vertices k n e := (model he k x).mpr (hx.symm ▸ y.val.property)
  have hh : key he x.val = some p := by
    rw [key_val,hx]
    exact congrArg some y.property
  exact ⟨⟨⟨_,hx'⟩,hh⟩,Subtype.ext (Subtype.ext hx)⟩

def zeroEquiv (k : Subfield ℂ) : Fibre he k none ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨⟨_,origin_model he k⟩,key_origin he⟩
  left_inv x := Subtype.ext (Subtype.ext ((key_none he).mp x.property).symm)
  right_inv _ := rfl

theorem fibre_over (k : Subfield ℂ) {u : Vec (deg n)}
    (h : ∃ a, key he a = some p) (hu : p.val = profileData u) :
    Nonempty (Fibre he k (some p) ≃
      ↥(BinaryForms.models k (relations (deg n)) ∩ (target n).profileSet u)) :=
  ⟨(Equiv.ofBijective _ (push_bijective he k h)).trans (fibreEquiv _ _ p hu)⟩

theorem fibre_small (k : Subfield ℂ) (h : ∃ a, key he a = some p) (hs : p.val.1 ≤ 3) :
    Nonempty (Fibre he k (some p) ≃ Unit) := by
  obtain ⟨u,hu⟩ := p.property
  obtain ⟨e'⟩ := fibre_over he k h hu.symm
  have hd' : distinct u ≤ 3 := (congrArg Prod.fst hu).trans_le hs
  rw [(relation_vertices (hd n) k).singleton hd'] at e'
  exact ⟨e'.trans (Equiv.Set.singleton _)⟩

theorem fibre_large (k : Subfield ℂ) (h : ∃ a, key he a = some p) (hs : 4 ≤ p.val.1) :
    Nonempty (Fibre he k (some p) ≃ k) := by
  obtain ⟨u,hu⟩ := p.property
  obtain ⟨e'⟩ := fibre_over he k h hu.symm
  have hd' : 4 ≤ distinct u := hs.trans_eq (congrArg Prod.fst hu).symm
  have hm := relation_vertices (hd n) k
  obtain ⟨e''⟩ := (target n).profile_card hm.split hm.algebraic hd'
  exact ⟨e'.trans e''⟩

theorem key_bound (h : ∃ a, key he a = some p) : p.val.1 ≤ n+1 := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨x,rfl,rfl⟩ := (key_some he).mp ha
  rcases LongScalar.normal (lower n) he x.val with h|⟨r,hr,u,hu⟩
  · exact (x.property h).elim
  obtain ⟨v,hv,hs,_⟩ := project_of_eq (target n) he (hn n) (x := x) hu (by omega)
  unfold map
  rw [hv,Diagram.key_map]
  change distinct v ≤ n+1
  have := distinct_le u
  omega

theorem compare (fields : 3 ≤ n → Nonempty (k ≃ L)) (p : Option (Profiles (deg n))) :
    Nonempty (Fibre he k p ≃ Fibre hf L p) := by
  cases p with
  | none => exact ⟨(zeroEquiv he k).trans (zeroEquiv hf L).symm⟩
  | some p =>
    by_cases h : ∃ a, key he a = some p
    · have h' := (key_exists he hf p).mp h
      by_cases hs : p.val.1 ≤ 3
      · exact ⟨(fibre_small he k h hs).some.trans (fibre_small hf L h' hs).some.symm⟩
      have hb' := key_bound he h
      obtain ⟨j⟩ := fields (by omega)
      exact ⟨(fibre_large he k h (by omega)).some.trans
        (j.trans (fibre_large hf L h' (by omega)).some.symm)⟩
    haveI : IsEmpty (Fibre he k (some p)) := ⟨fun a ↦ h ⟨_,a.property⟩⟩
    haveI : IsEmpty (Fibre hf L (some p)) :=
      ⟨fun b ↦ h ((key_exists he hf p).mpr ⟨_,b.property⟩)⟩
    exact ⟨Equiv.equivOfIsEmpty _ _⟩

theorem biject (fields : 3 ≤ n → Nonempty (k ≃ L)) :
    ∃ j : vertices k n e ≃ vertices L n f, ∀ a, key he a.val = key hf (j a).val := by
  let q (p) := (compare he hf fields p).some
  let j := (Equiv.sigmaFiberEquiv (fun x : vertices k n e ↦ key he x.val)).symm.trans
    ((Equiv.sigmaCongrRight q).trans (Equiv.sigmaFiberEquiv (fun y : vertices L n f ↦ key hf y.val)))
  exact ⟨j,fun a ↦ (q (key he a.val) ⟨a,rfl⟩).property.symm⟩

end Projection

end FiniteHilbert.LongScalar
