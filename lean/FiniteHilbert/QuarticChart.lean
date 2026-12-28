import FiniteHilbert.QuarticScaling
import FiniteHilbert.FormUpper

/-!
# The quartic chart in the scalar-tail monomial basis

Nonzero quartics give actual classes. Whenever the first coefficient
is nonzero, the normalized tuple gives a law in the same fixed basis.
-/

noncomputable section
open HilbertModality FiniteHilbert.ScalarTail
namespace FiniteHilbert.TerminalQuartic

variable {A : LocalModel} {q : Q}

def Q.coeff (q : Q) (i : ℕ) : ℂ :=
  if i = 1 then q.b else if i = 2 then q.a*q.c else if i = 3 then q.a^2*q.d else q.a^3*q.e

theorem form_iff (ha : HasHilbert A H) : Has A q.unit ↔ Form A 4 4 q.coeff := by
  constructor
  · rintro ⟨x,y,z,g,h₀,h₁,h₂,h₃,h₄⟩
    simp only [Q.unit,map_one,one_mul] at h₀
    subst z
    refine ⟨x,y,g,ha.2.2.1,?_⟩
    intro p i hi hp
    simp only [Q.unit] at h₁ h₂ h₃ h₄
    rcases (by omega : p = 3 ∧ i = 1 ∨ p = 2 ∧ i = 2 ∨ p = 1 ∧ i = 3 ∨ p = 0 ∧ i = 4)
      with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [Q.coeff,h₁,h₂,h₃,h₄,Algebra.smul_def]
  rintro ⟨x,y,w⟩
  refine ⟨x,y,x^4,w.gen,by simp [Q.unit],?_,?_,?_,?_⟩
  · simpa [Q.coeff,Q.unit,Algebra.smul_def] using w.top 3 1 (by decide) rfl
  · simpa [Q.coeff,Q.unit,Algebra.smul_def] using w.top 2 2 (by decide) rfl
  · simpa [Q.coeff,Q.unit,Algebra.smul_def] using w.top 1 3 (by decide) rfl
  simpa [Q.coeff,Q.unit,Algebra.smul_def] using w.top 0 4 (by decide) rfl

def frame : Frame 4 4 (radicalDim H) :=
  (Pi.basisFun ℂ _).reindex
    (Fintype.equivOfCardEq (show Fintype.card (Idx 4 4) =
      Fintype.card (Fin (radicalDim H)) by decide)).symm

theorem models (ha : HasHilbert A H) (h : Has A q) (hq : q.a ≠ 0) :
    ModelsLaw A (law frame q.coeff) := by
  obtain ⟨x,y,w⟩ := (form_iff ha).mp ((unit_iff hq).mpr h)
  exact w.models _ ha (by decide) le_rfl

theorem mem (f : Coeff) : law frame f ∈ X H := by
  obtain ⟨A,ha⟩ := (show Admissible H from by unfold Admissible; decide).realizable
  obtain ⟨a,b,c,d,h⟩ := with_root ha
  obtain ⟨t,ht⟩ := nonzero_chart (h.ne_zero ha)
  exact mem_of_one frame (by decide) le_rfl ((models ha (h.shear t) ht).mem_X ha) f

def chart (q : Q) : Locus H := ⟨law frame q.coeff,mem q.coeff⟩

theorem chart_iff (X : Classes H) (hq : q.a ≠ 0) :
    Has X.out.val q ↔ X = ofLaw (chart q) := by
  rw [eq_ofLaw_iff]
  constructor
  · intro h
    exact (isomorphic_iff_lawOrbit (rep_models X) (models X.out.property h hq)).mp ⟨AlgEquiv.refl⟩
  intro h
  apply (unit_iff hq).mp
  apply (form_iff X.out.property).mpr
  exact of_models frame (by decide) le_rfl X.out.property.2.2.1
    (Parameters.change_model (rep_models X) h)

theorem exists_unique (hq : q ≠ 0) : ∃! X : Classes H, Has X.out.val q := by
  obtain ⟨t,ht⟩ := nonzero_chart hq
  have he (X : Classes H) : Has X.out.val q ↔ X = ofLaw (chart (q.shear t)) :=
    (shear_iff t).symm.trans (chart_iff _ ht)
  exact ⟨_,(he _).mpr rfl,fun X ↦ (he X).mp⟩

end FiniteHilbert.TerminalQuartic
