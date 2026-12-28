import FiniteHilbert.Classes
import FiniteHilbert.OrbitPrime

/-!
# Components of the fixed-function law locus

An irreducible subset of an affine space is characterized by primality of its
vanishing ideal. Components of a subspace are its maximal irreducible subsets.
This formulation also applies when the subspace itself is only locally closed.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert

variable {H : HF}

def orbit (a : Classes H) : Set (Law (radicalDim H)) := lawOrbit (rep a).val

def orbitClosure (a : Classes H) : Set (Law (radicalDim H)) :=
  X H ∩ lawClosure (orbit a)

/-- Closed in the fixed-function locus. -/
def ClosedOrbit (a : Classes H) : Prop := orbitClosure a = orbit a

def IrreducibleIn (H : HF) (S : Set (Law (radicalDim H))) : Prop :=
  S ⊆ X H ∧ (equations S).IsPrime

abbrev Components (H : HF) := {S // Maximal (IrreducibleIn H) S}

theorem orbit_subset (a : Classes H) : orbit a ⊆ X H :=
  lawOrbit_subset_X (rep a).property

theorem orbit_subset_own_closure (a : Classes H) : orbit a ⊆ orbitClosure a :=
  Set.subset_inter (orbit_subset a) (subset_lawClosure _)

theorem equations_orbitClosure (a : Classes H) :
    equations (orbitClosure a) = equations (orbit a) := by
  apply le_antisymm (equations_anti (orbit_subset_own_closure a))
  exact subset_lawClosure_iff.mp Set.inter_subset_right

theorem orbitClosure_irreducible (a : Classes H) : IrreducibleIn H (orbitClosure a) := by
  refine ⟨Set.inter_subset_left, ?_⟩
  rw [equations_orbitClosure]
  exact orbit_prime _

theorem law_in_orbit (b : Locus H) : b.val ∈ orbit (ofLaw b) :=
  (eq_ofLaw_iff _ _).mp rfl

theorem relative_closure_iff (b : Locus H) (a : Classes H) :
    b.val ∈ orbitClosure a ↔ ofLaw b ≤ a := by
  rw [← ofLaw_rep a, ofLaw_le_iff, ofLaw_rep]
  exact and_iff_right b.property

theorem le_iff_equations (a b : Classes H) :
    a ≤ b ↔ equations (orbit b) ≤ equations (orbit a) := degenerates_iff

theorem orbitClosure_subset_iff (a b : Classes H) :
    orbitClosure a ⊆ orbitClosure b ↔ a ≤ b := by
  constructor
  · intro h
    have he := equations_anti h
    rw [equations_orbitClosure, equations_orbitClosure] at he
    exact (le_iff_equations a b).mpr he
  intro h c hc
  let z : Locus H := ⟨c, hc.1⟩
  exact (relative_closure_iff z _).mpr (((relative_closure_iff z _).mp hc).trans h)

theorem orbitClosure_injective (H : HF) : Function.Injective (orbitClosure (H := H)) :=
  fun _ _ h ↦ le_antisymm ((orbitClosure_subset_iff _ _).mp h.le)
    ((orbitClosure_subset_iff _ _).mp h.ge)

theorem closedOrbit_iff (a : Classes H) : ClosedOrbit a ↔ IsMin a := by
  constructor
  · intro h b hb
    have he : (rep b).val ∈ orbitClosure a := ⟨(rep b).property, hb⟩
    rw [show orbitClosure a = orbit a from h] at he
    exact le_of_eq (((eq_ofLaw_iff a (rep b)).mpr he).trans (ofLaw_rep b))
  intro h
  refine Set.Subset.antisymm ?_ (orbit_subset_own_closure _)
  intro b hb
  let z : Locus H := ⟨b, hb.1⟩
  have hz := (relative_closure_iff z a).mp hb
  exact (eq_ofLaw_iff a z).mp (le_antisymm (h hz) hz)

def closedOrbitEquiv (H : HF) : {a : Classes H // ClosedOrbit a} ≃ {a : Classes H // IsMin a} :=
  Equiv.subtypeEquiv (Equiv.refl _) closedOrbit_iff

/-- Finiteness is only needed here. A prime containing a finite intersection
contains one of the ideals, even if the orbits have different dimensions. -/
theorem irreducible_subset_orbitClosure [Finite (Classes H)]
    {S : Set (Law (radicalDim H))} (hs : IrreducibleIn H S) :
    ∃ a : Classes H, S ⊆ orbitClosure a := by
  classical
  letI := Fintype.ofFinite (Classes H)
  let I := fun a : Classes H ↦ equations (orbit a)
  have h : Finset.univ.inf I ≤ equations S := by
    intro p hp
    apply mem_equations.mpr
    intro b hb
    let z : Locus H := ⟨b, hs.1 hb⟩
    have he : p ∈ I (ofLaw z) := (Finset.inf_le (f := I) (Finset.mem_univ (ofLaw z))) hp
    exact mem_equations.mp he _ (law_in_orbit z)
  obtain ⟨a, _, ha⟩ := hs.2.inf_le'.mp h
  exact ⟨a, Set.subset_inter hs.1 (subset_lawClosure_iff.mpr ha)⟩

theorem component_iff_max [Finite (Classes H)] (a : Classes H) :
    Maximal (IrreducibleIn H) (orbitClosure a) ↔ IsMax a := by
  constructor
  · intro h b hb
    exact (orbitClosure_subset_iff _ _).mp
      (h.2 (orbitClosure_irreducible b) ((orbitClosure_subset_iff a b).mpr hb))
  intro h
  refine ⟨orbitClosure_irreducible a, ?_⟩
  intro S hs ha
  obtain ⟨b, hb⟩ := irreducible_subset_orbitClosure hs
  exact hb.trans ((orbitClosure_subset_iff _ _).mpr
    (h ((orbitClosure_subset_iff _ _).mp (ha.trans hb))))

/-- The correspondence takes a maximal class to the closure of its orbit. -/
def componentEquiv (H : HF) [Finite (Classes H)] :
    {a : Classes H // IsMax a} ≃ Components H := by
  let f : {a : Classes H // IsMax a} → Components H :=
    fun a ↦ ⟨orbitClosure a.val, (component_iff_max a.val).mpr a.property⟩
  refine Equiv.ofBijective f ⟨fun _ _ h ↦ Subtype.ext (orbitClosure_injective H
    (congrArg Subtype.val h)), ?_⟩
  rintro ⟨S, hs⟩
  obtain ⟨a, ha⟩ := irreducible_subset_orbitClosure hs.1
  have he := Set.Subset.antisymm (hs.2 (orbitClosure_irreducible a) ha) ha
  subst S
  exact ⟨⟨a, (component_iff_max a).mp hs⟩, rfl⟩

theorem irreducible_locus_iff [Finite (Classes H)] :
    (equations (X H)).IsPrime ↔ ∃ a : Classes H, ∀ b, b ≤ a := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := irreducible_subset_orbitClosure (H := H) ⟨Set.Subset.rfl, h⟩
    exact ⟨a, fun b ↦ (orbitClosure_subset_iff b a).mp (Set.inter_subset_left.trans ha)⟩
  rintro ⟨a, ha⟩
  have he : X H = orbitClosure a :=
    Set.Subset.antisymm (fun b hb ↦ (relative_closure_iff ⟨b, hb⟩ a).mpr (ha _))
      Set.inter_subset_left
  rw [he]
  exact (orbitClosure_irreducible a).2

end FiniteHilbert
