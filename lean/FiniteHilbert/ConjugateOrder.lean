import FiniteHilbert.FormLower
import FiniteHilbert.ClassRelations

/-!
# Field automorphisms of the specialization poset

Twisting every entry of a radical table is independent of the choice
of the table. The induced permutation preserves and reflects orbit
closure, by transporting the coefficients of each equation.
-/

noncomputable section
open HilbertModality MvPolynomial FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable (σ : ℂ ≃+* ℂ) {d : ℕ} {H : HF}

theorem conjugate_cancel (b : Law d) : conjugate σ.symm (conjugate σ b) = b := by
  apply lawCoordinates_injective
  rw [coord_conjugate,coord_conjugate]
  funext i
  exact σ.symm_apply_apply _

private theorem pull_equation {ι : Type} (x : ι → ℂ) (p : MvPolynomial ι ℂ) :
    σ.symm (eval (σ ∘ x) p) = eval x (MvPolynomial.map (σ.symm : ℂ →+* ℂ) p) := by
  rw [eval_map,← RingEquiv.coe_toRingHom σ.symm,eval₂_comp]
  rw [show (σ.symm : ℂ →+* ℂ) ∘ σ ∘ x = x from funext fun i ↦ σ.symm_apply_apply _]

theorem conjugate_specialization {a b : Law d} (h : Degenerates a b) :
    Degenerates (conjugate σ a) (conjugate σ b) := by
  refine mem_lawClosure.mpr fun p hp ↦ σ.symm.injective ?_
  rw [map_zero,coord_conjugate,pull_equation]
  apply mem_lawClosure.mp h
  refine mem_equations.mpr fun c hc ↦ ?_
  rw [← pull_equation,← coord_conjugate,mem_equations.mp hp _ (conjugate_orbit σ hc),map_zero]

theorem conjugate_specialization_iff (a b : Law d) :
    Degenerates (conjugate σ a) (conjugate σ b) ↔ Degenerates a b :=
  ⟨fun h ↦ by simpa only [conjugate_cancel] using conjugate_specialization σ.symm h,
    conjugate_specialization σ⟩

def twistClass (a : Classes H) : Classes H :=
  ofLaw ⟨conjugate σ (rep a).val,conjugate_locus σ (rep a).property⟩

theorem twistClass_law (b : Locus H) :
    twistClass σ (ofLaw b) = ofLaw (H := H) ⟨conjugate σ b.val,conjugate_locus σ b.property⟩ :=
  (ofLaw_eq_iff _ _).mpr (conjugate_orbit σ (lawOrbit_symm (rep_ofLaw_orbit b)))

theorem twistClass_cancel (a : Classes H) :
    twistClass σ.symm (twistClass σ a) = a := by
  obtain ⟨b,rfl⟩ := ofLaw_surjective H a
  rw [twistClass_law,twistClass_law]
  exact congrArg ofLaw (Subtype.ext (conjugate_cancel σ _))

def twistOrder (H : HF) : Classes H ≃o Classes H where
  toFun := twistClass σ
  invFun := twistClass σ.symm
  left_inv := twistClass_cancel σ
  right_inv := twistClass_cancel σ.symm
  map_rel_iff' := by
    intro a b
    change ofLaw _ ≤ ofLaw _ ↔ a ≤ b
    rw [ofLaw_le_iff,le_iff]
    exact conjugate_specialization_iff _ _ _

theorem twist_encodes {x : Table H} {a : Classes H} (h : Encodes x a) :
    Encodes (σ ∘ x) (twistOrder σ H a) := by
  obtain ⟨u,rfl,rfl⟩ := h
  exact ⟨_,coord_conjugate σ u.val,(twistClass_law σ u).symm⟩


theorem twist_arrow (a b : Classes H) :
    Arrow (twistOrder σ H a) (twistOrder σ H b) ↔ Arrow a b :=
  apply_covBy_apply_iff (twistOrder σ H)

theorem encodes_iff_tables {x : Table H} {a : Classes H} :
    Encodes x a ↔ x ∈ tablesOf a := by
  rw [tablesOf_eq]
  constructor
  · rintro ⟨u,rfl,rfl⟩
    exact ⟨u.val,(eq_ofLaw_iff _ u).mp rfl,rfl⟩
  rintro ⟨b,hb,rfl⟩
  let u : Locus H := ⟨b,orbit_subset a hb⟩
  exact ⟨u,rfl,((eq_ofLaw_iff a u).mpr hb).symm⟩

variable {σ} {k : Subfield ℂ} {B : Set ℂ}

theorem Fixes.class_of_table (hσ : Fixes k B σ) {x : Table H} {a : Classes H}
    (hx : Encodes x a) (hb : Set.range x ⊆ B) : twistOrder σ H a = a := by
  have h := twist_encodes σ hx
  rw [show σ ∘ x = x from funext fun i ↦ hσ.2 _ (hb (Set.mem_range_self i))] at h
  exact h.unique hx

theorem Fixes.dimension (hσ : Fixes k B σ) (a : Classes H) :
    orbitDimension (twistOrder σ H a) = orbitDimension a := by
  let S := stratum H (orbitDimension a)
  have hx := ((encodes_rep a).mem_iff S).mpr (show a ∈ S from rfl)
  apply ((twist_encodes σ (encodes_rep a)).mem_iff S).mp
  unfold S at *
  rw [laws_stratum] at hx ⊢
  exact locus_stable k H _ σ (hσ.mono (Set.empty_subset _)) _ hx

end FiniteHilbert.Parameters
