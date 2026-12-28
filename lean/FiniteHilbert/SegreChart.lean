import FiniteHilbert.SegreAlgebras

/-! A regular pencil may always be put in the chart where the first member is invertible. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre

open scoped Classical

open SingularPencil
variable {n q : ℕ} {A B : Projection n 2} {x y : Classes [1,n,2]} {L M : Blocks ℂ}

theorem complete_row {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ w : Vec 2 ≃ₗ[ℂ] Vec 2, ∀ z, w z 0 = a*z 0 + b*z 1 := by
  rcases h with h|h
  · obtain ⟨w,hw⟩ := from_coeff (show a*1-b*0 ≠ 0 by simpa using h)
    exact ⟨w,hw.1⟩
  obtain ⟨w,hw⟩ := from_coeff (show a*0-b*1 ≠ 0 by simpa using h)
  exact ⟨w,hw.1⟩

theorem regular_chart (ha : law A ∈ orbit x) (hs : ¬Singular A) :
    ∃ B : Projection n 2, law B ∈ orbit x ∧ Regular (tensor B) first := by
  unfold Singular AllSingular at hs
  push_neg at hs
  obtain ⟨a,b,hn,hi⟩ := hs
  obtain ⟨w,hw⟩ := complete_row hn
  let B := w.toLinearMap.comp A
  have hb : Function.Surjective B := w.surjective.comp (surj_of_orbit ha)
  have ho : law B ∈ lawOrbit (law A) :=
    (orbit_congruence (surj_of_orbit ha) hb).mpr
      ⟨w,LinearEquiv.refl ℂ _,fun _ _ ↦ rfl⟩
  have he : member (tensor B) first = a • row₀ A + b • row₁ A := by
    exact LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ hw (tensor A u v)
  have hj : Function.Injective (member (tensor B) first) := by
    rw [he,injective_iff_map_eq_zero]
    exact fun u hu ↦ by_contra fun hn ↦ hi u hn hu
  exact ⟨B,lawOrbit_trans ha ho,hj,
    (injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp hj⟩

theorem Represents.regular (h : Represents L x) : x ∉ locus n := by
  obtain ⟨A,k,ha,_⟩ := h
  rw [in_locus ha]
  intro hs
  obtain ⟨v,hv,he⟩ := hs 1 0 (Or.inl one_ne_zero)
  rw [one_smul,zero_smul,add_zero] at he
  exact hv (k.1 (he.trans (map_zero _).symm))

theorem Represents.properties (h : Represents L x) :
    Admissible L ∧ size L = n := by
  obtain ⟨A,k,ha,hr⟩ := h
  exact ⟨hr.nonscalar.mpr ((onto_iff k).mp (surj_of_orbit ha)),hr.dim.trans (by simp [Vec])⟩

theorem regular_iff (x : Classes [1,n,2]) :
    x ∉ locus n ↔ ∃ L : Blocks ℂ, Represents L x := by
  constructor
  · intro h
    obtain ⟨A,ha⟩ := projection_in_orbit x
    obtain ⟨B,hb,k⟩ := regular_chart ha (mt (in_locus ha).mpr h)
    obtain ⟨L,hr⟩ := record (op k)
    exact ⟨L,B,k,hb,hr⟩
  rintro ⟨L,h⟩
  exact h.regular

end FiniteHilbert.Segre
