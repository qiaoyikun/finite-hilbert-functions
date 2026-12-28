import FiniteHilbert.ConjugateSquare
import FiniteHilbert.ConjugateOrder

/-!
# Conjugation of quadratic presentations

The companion's splitting of the radical is an arbitrary linear
equivalence. We conjugate separately in its two summands. Comparing
that operation with coordinatewise conjugation gives a linear
change of basis, which is all we need in the orbit.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters
namespace FiniteHilbert.SymSq

attribute [local instance] RingHomInvPair.of_ringEquiv

variable (σ : ℂ ≃+* ℂ) {n q : ℕ}

def twistProjection (A : Projection n q) : Projection n q :=
  (twist σ (Fin q)).toLinearMap.comp
    (A.comp (twist σ (Sym2 (Fin n))).symm.toLinearMap)

theorem twistProjection_apply (A : Projection n q) (z : Space n) :
    twistProjection σ A (twist σ _ z) = twist σ _ (A z) := by
  simp only [twistProjection,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]

theorem twist_ker (A : Projection n q) (z : Space n) :
    twist σ _ z ∈ LinearMap.ker (twistProjection σ A) ↔ z ∈ LinearMap.ker A := by
  rw [LinearMap.mem_ker,twistProjection_apply,LinearEquiv.map_eq_zero_iff,LinearMap.mem_ker]

private def twistPair (n q : ℕ) :
    (Vec n × Vec q) ≃ₛₗ[(σ : ℂ →+* ℂ)] (Vec n × Vec q) where
  toEquiv := (twist σ _).toEquiv.prodCongr (twist σ _).toEquiv
  map_add' x y := Prod.ext (map_add (twist σ _) x.1 y.1) (map_add (twist σ _) x.2 y.2)
  map_smul' _ _ := Prod.ext (LinearEquiv.map_smulₛₗ _ _ _) (LinearEquiv.map_smulₛₗ _ _ _)

def twistSplit (n q : ℕ) :
    Vec (n+q) ≃ₛₗ[(σ : ℂ →+* ℂ)] Vec (n+q) :=
  ((Quad.split n q).trans (twistPair σ n q)).trans (Quad.split n q).symm

theorem twistSplit_front (n q : ℕ) (x : Vec (n+q)) :
    Quad.front n q (twistSplit σ n q x) = twist σ _ (Quad.front n q x) := by
  change (Quad.split n q ((Quad.split n q).symm _)).1 = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem twistSplit_right (n q : ℕ) (y : Vec q) :
    twistSplit σ n q (Quad.right n q y) = Quad.right n q (twist σ _ y) := by
  change (Quad.split n q).symm (twistPair σ n q
    (Quad.split n q ((Quad.split n q).symm (0,y)))) = _
  rw [LinearEquiv.apply_symm_apply]
  change (Quad.split n q).symm (twist σ _ 0,twist σ _ y) = _
  rw [map_zero]
  rfl


theorem twistSplit_mul (A : Projection n q) (x y : Vec (n+q)) :
    twistSplit σ n q (law A x y) =
      law (twistProjection σ A) (twistSplit σ n q x) (twistSplit σ n q y) := by
  rw [law_apply,law_apply,twistSplit_front,twistSplit_front,← twist_mul,
    twistProjection_apply,twistSplit_right]

theorem twistProjection_orbit (A : Projection n q) :
    law (twistProjection σ A) ∈ lawOrbit (conjugate σ (law A)) := by
  let e := twist σ (Fin (n+q))
  let g : Vec (n+q) ≃ₗ[ℂ] Vec (n+q) := e.symm.trans (twistSplit σ n q)
  have hg (v : Vec (n+q)) : g (e v) = twistSplit σ n q v := by
    simp only [g,LinearEquiv.trans_apply,e.symm_apply_apply]
  refine ⟨g,fun u v ↦ ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective u
  obtain ⟨y,rfl⟩ := e.surjective v
  rw [hg,hg,conjugate_mul,hg,twistSplit_mul]

theorem twistProjection_mem {a : Classes [1,n,q]} {A : Projection n q} (ha : law A ∈ orbit a) :
    law (twistProjection σ A) ∈ orbit (twistOrder σ [1,n,q] a) := by
  have he : lawCoordinates (law A) ∈ tablesOf a :=
    (tablesOf_eq a).symm ▸ ⟨law A,ha,rfl⟩
  have ht := encodes_iff_tables.mp (twist_encodes σ (encodes_iff_tables.mpr he))
  rw [tablesOf_eq,← coord_conjugate] at ht
  obtain ⟨_,hb,he⟩ := ht
  exact lawOrbit_trans (lawCoordinates_injective he ▸ hb) (twistProjection_orbit σ A)

end FiniteHilbert.SymSq
