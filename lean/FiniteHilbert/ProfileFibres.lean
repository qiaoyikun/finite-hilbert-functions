import FiniteHilbert.FieldVertices

/-! Match the fibres of the profile maps. The range of possible
profiles is common to both diagrams and all base fields. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical
open Presentation

variable {H : HF} {d : ℕ} {u v w : Vec d} {x y z : Classes H}
open Parameters Descent
variable {k : Subfield ℂ}
variable {K : HF} {D : Diagram H d} {E : Diagram K d}
variable {S : Set (Classes H)} {T : Set (Classes K)} {L : Subfield ℂ}

def profileData (u : Vec d) := (distinct u,weightCount u)
abbrev Profiles (d : ℕ) := Set.range (profileData (d := d))

theorem profileData_eq : profileData u = profileData v ↔ SameProfile u v := by
  simp only [profileData,Prod.mk.injEq,SameProfile]

def Diagram.key (D : Diagram H d) (a : Classes H) : Profiles d :=
  ⟨profileData (D.onto a).choose,Set.mem_range_self _⟩

theorem Diagram.key_map (D : Diagram H d) (u : Vec d) :
    (D.key (D.map u)).val = profileData u :=
  profileData_eq.mpr (D.profile (D.onto _).choose_spec)

theorem Diagram.key_eq (D : Diagram H d) (u : Vec d) (x : Classes H) :
    (D.key x).val = profileData u ↔ x ∈ D.profileSet u := by
  constructor
  · obtain ⟨v,rfl⟩ := D.onto x
    rw [D.key_map]
    exact fun h ↦ ⟨_,profileData_eq.mp h.symm,rfl⟩
  rintro ⟨v,hv,rfl⟩
  rw [D.key_map]
  exact (profileData_eq.mpr hv).symm

def profileOn (D : Diagram H d) (S : Set (Classes H)) : S → Profiles d :=
  fun a ↦ D.key a.val

def fibreEquiv (D : Diagram H d) (S : Set (Classes H)) (p : Profiles d)
    (he : p.val = profileData u) :
    {a // profileOn D S a = p} ≃ ↥(S ∩ D.profileSet u) where
  toFun a := ⟨a.val.val,a.val.property,
    (D.key_eq _ _).mp ((congrArg Subtype.val a.property).trans he)⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,
    Subtype.ext (((D.key_eq _ _).mpr x.property.2).trans he.symm)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem FieldVertices.singleton (h : FieldVertices D k S) (hs : distinct u ≤ 3) :
    S ∩ D.profileSet u = {D.map u} := by
  rw [D.profile_few hs,Set.inter_eq_self_of_subset_right]
  exact Set.singleton_subset_iff.mpr (h.split (D.split_few k hs))

theorem FieldVertices.compare (h : FieldVertices D k S) (g : FieldVertices E L T)
    (fields : k ≃ L) (p : Profiles d) :
    Nonempty ({a // profileOn D S a = p} ≃ {b // profileOn E T b = p}) := by
  obtain ⟨u,hu⟩ := p.property
  suffices h₁ : Nonempty (↥(S ∩ D.profileSet u) ≃ ↥(T ∩ E.profileSet u)) by
    exact h₁.map (fun e ↦ (fibreEquiv D S p hu.symm).trans (e.trans (fibreEquiv E T p hu.symm).symm))
  by_cases hs : distinct u ≤ 3
  · rw [h.singleton hs,g.singleton hs]
    exact ⟨(Equiv.Set.singleton.{1} _).trans (Equiv.Set.singleton _).symm⟩
  obtain ⟨e⟩ := D.profile_card h.split h.algebraic (u := u) (by omega)
  obtain ⟨e'⟩ := E.profile_card g.split g.algebraic (u := u) (by omega)
  exact ⟨e.trans (fields.trans e'.symm)⟩

theorem FieldVertices.biject (h : FieldVertices D k S) (g : FieldVertices E L T)
    (fields : k ≃ L) : ∃ e : S ≃ T, ∀ a, D.key a.val = E.key (e a).val := by
  let f (p) := (h.compare g fields p).some
  let e := (Equiv.sigmaFiberEquiv (profileOn D S)).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv (profileOn E T)))
  exact ⟨e,fun a ↦ (f (profileOn D S a) ⟨a,rfl⟩).property.symm⟩

theorem key_strict (hd : 0 < d) {a b : Classes K} (hx : D.key x = E.key a)
    (hy : D.key y = E.key b) : x < y ↔ a < b := by
  obtain ⟨u,rfl⟩ := D.onto x
  obtain ⟨v,rfl⟩ := D.onto y
  obtain ⟨p,rfl⟩ := E.onto a
  obtain ⟨q,rfl⟩ := E.onto b
  rw [Subtype.ext_iff,D.key_map,E.key_map,profileData_eq] at hx hy
  rw [D.strict hd,E.strict hd,Overlap,Overlap,hx.sizes_eq,hy.sizes_eq,hx.1,hy.1]

theorem key_dimension {a : Classes K} (hx : D.key x = E.key a) :
    fiberDimension x = fiberDimension a := by
  obtain ⟨u,rfl⟩ := D.onto x
  obtain ⟨v,rfl⟩ := E.onto a
  rw [Subtype.ext_iff,D.key_map,E.key_map,profileData_eq] at hx
  rw [D.dim,E.dim,hx.1]

end FiniteHilbert.BinaryForms
