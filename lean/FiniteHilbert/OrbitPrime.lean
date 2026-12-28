import FiniteHilbert.Orbit

/-!
# Irreducibility of an orbit

After clearing denominators by the adjugate, the orbit is the polynomial image
of a principal open set of matrices with an extra nonzero scalar coordinate.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace FiniteHilbert

variable {d : ℕ}

theorem equations_ne_top {S : Set (Law d)} (h : S.Nonempty) : equations S ≠ ⊤ := by
  obtain ⟨b, hb⟩ := h
  intro he
  have h1 : (1 : LawPoly d) ∈ equations S := by rw [he]; trivial
  exact one_ne_zero ((map_one _).symm.trans (mem_equations.mp h1 b hb))

/-- The polynomial image of a nonempty principal open is irreducible. -/
theorem prime_of_parametrization {ι : Type} {S : Set (Law d)}
    (hS : S.Nonempty) (f : (ι → ℂ) → Law d) (g : (ι → ℂ) → ℂ)
    (hf : ∀ i, PolyOn id (fun x ↦ lawCoordinates (f x) i)) (hg : PolyOn id g)
    (hs : ∀ x, g x ≠ 0 → f x ∈ S)
    (he : ∀ b ∈ S, ∃ x, g x ≠ 0 ∧ f x = b) : (equations S).IsPrime := by
  refine ⟨equations_ne_top hS, ?_⟩
  intro p q hpq
  obtain ⟨u, hu⟩ := PolyOn.eval (y := fun x ↦ lawCoordinates (f x)) hf p
  obtain ⟨v, hv⟩ := PolyOn.eval (y := fun x ↦ lawCoordinates (f x)) hf q
  change ∀ t, eval (lawCoordinates (f t)) p = eval t u at hu
  change ∀ t, eval (lawCoordinates (f t)) q = eval t v at hv
  obtain ⟨w, hw⟩ := hg
  have hw' : w ≠ 0 := by
    obtain ⟨b, hb⟩ := hS
    obtain ⟨x, hx, _⟩ := he b hb
    exact fun hz ↦ hx (by rw [hw, hz, map_zero])
  have h : u * v * w = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_mul, map_zero]
    by_cases hx : g x = 0
    · exact mul_eq_zero_of_right _ ((hw x).symm.trans hx)
    apply mul_eq_zero_of_left
    have hh := mem_equations.mp hpq _ (hs x hx)
    rwa [map_mul, hu, hv] at hh
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hw') with h | h
  · left
    refine mem_equations.mpr fun b hb ↦ ?_
    obtain ⟨x, _, rfl⟩ := he b hb
    rw [hu, h, map_zero]
  · right
    refine mem_equations.mpr fun b hb ↦ ?_
    obtain ⟨x, _, rfl⟩ := he b hb
    rw [hv, h, map_zero]

namespace OrbitParam

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Param (d : ℕ) := (Fin d × Fin d ⊕ Unit) → ℂ

def mat (x : Param d) : Mat d := Matrix.of fun i j ↦ x (.inl (i,j))
def scalar (x : Param d) := x (.inr ())
def scale (x : Param d) := scalar x * (mat x).det ^ 2

def product (b : Law d) (x : Param d) : Law d :=
  let M := Matrix.toLin' (mat x)
  let A := Matrix.toLin' (mat x).adjugate
  scalar x • (((b.comp A).compl₂ A).compr₂ M)

theorem product_apply (b : Law d) (x : Param d) (u v : Vec d) :
    product b x u v = scalar x • Matrix.toLin' (mat x)
      (b (Matrix.toLin' (mat x).adjugate u) (Matrix.toLin' (mat x).adjugate v)) := rfl

theorem adj_apply (M : Mat d) (u : Vec d) :
    Matrix.toLin' M.adjugate (Matrix.toLin' M u) = M.det • u := by
  rw [← Matrix.toLin'_mul_apply, Matrix.adjugate_mul, map_smul, Matrix.toLin'_one]
  rfl

theorem product_matrix (b : Law d) (x : Param d) (u v : Vec d) :
    product b x (Matrix.toLin' (mat x) u) (Matrix.toLin' (mat x) v) =
      scale x • Matrix.toLin' (mat x) (b u v) := by
  rw [product_apply, adj_apply, adj_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_smul, scale, sq]

theorem mem (b : Law d) (x : Param d) (hx : scale x ≠ 0) : product b x ∈ lawOrbit b := by
  let L := Matrix.toLin' (mat x)
  have hd : (mat x).det ≠ 0 := fun h ↦ hx (by simp [scale, h])
  have hi : Function.Injective L := by
    intro u v h
    apply smul_right_injective (Vec d) hd
    exact (adj_apply (mat x) u).symm.trans ((congrArg (Matrix.toLin' (mat x).adjugate) h).trans
      (adj_apply (mat x) v))
  let F := (scale x)⁻¹ • L
  have hinj : Function.Injective F := (smul_right_injective _ (inv_ne_zero hx)).comp hi
  refine ⟨LinearEquiv.ofBijective F ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩, ?_⟩
  intro u v
  change (scale x)⁻¹ • L (b u v) = product b x ((scale x)⁻¹ • L u) ((scale x)⁻¹ • L v)
  unfold L
  rw [map_smul (product b x), LinearMap.smul_apply, map_smul, product_matrix, inv_smul_smul₀ hx]

theorem onto (b c : Law d) (h : c ∈ lawOrbit b) :
    ∃ x, scale x ≠ 0 ∧ product b x = c := by
  obtain ⟨g, hg⟩ := h
  let M := LinearMap.toMatrix' g.toLinearMap
  let x : Param d := Sum.elim (fun ij ↦ M ij.1 ij.2) (fun _ ↦ (M.det ^ 2)⁻¹)
  have hd : M.det ≠ 0 := by
    rw [show M = LinearMap.toMatrix' g.toLinearMap from rfl, LinearMap.det_toMatrix']
    exact g.isUnit_det'.ne_zero
  have hs : scale x = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hd)
  have hm : Matrix.toLin' (mat x) = g.toLinearMap := Matrix.toLin'_toMatrix' _
  refine ⟨x, hs.symm ▸ one_ne_zero, LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_⟩
  obtain ⟨u, rfl⟩ := g.surjective u
  obtain ⟨v, rfl⟩ := g.surjective v
  simpa only [hm, hs, one_smul, LinearEquiv.coe_coe, hg] using product_matrix b x u v

theorem mat_poly (i j : Fin d) : PolyOn id (fun x : Param d ↦ mat x i j) :=
  PolyOn.coord (id : Param d → Param d) (.inl (i,j))

theorem scale_poly : PolyOn id (scale (d := d)) :=
  (PolyOn.coord (id : Param d → Param d) (.inr ())).mul ((PolyOn.det (M := mat) mat_poly).pow 2)

theorem mul_poly (M : Param d → Mat d) (v : Param d → Vec d)
    (hm : ∀ i j, PolyOn id (fun x ↦ M x i j)) (hv : ∀ i, PolyOn id (fun x ↦ v x i))
    (i : Fin d) : PolyOn id (fun x ↦ Matrix.toLin' (M x) (v x) i) :=
  PolyOn.sum (f := fun x j ↦ M x i j * v x j) fun j ↦ (hm i j).mul (hv j)

theorem product_poly (b : Law d) (i : LawIndex d) :
    PolyOn id (fun x ↦ lawCoordinates (product b x) i) := by
  obtain ⟨i, j, k⟩ := i
  let a (i : Fin d) (x : Param d) := Matrix.toLin' (mat x).adjugate (basisVector i)
  have ha (i l : Fin d) : PolyOn id (fun x ↦ a i x l) :=
    mul_poly (fun x ↦ (mat x).adjugate) (fun _ ↦ basisVector i)
      (PolyOn.adjugate (M := mat) mat_poly) (fun _ ↦ PolyOn.const id _) l
  exact (PolyOn.coord (id : Param d → Param d) (.inr ())).mul
    (mul_poly mat (fun x ↦ b (a i x) (a j x)) mat_poly
      (PolyOn.law_apply (β := fun _ ↦ b) (u := a i) (v := a j)
        (fun _ ↦ PolyOn.const id _) (ha i) (ha j)) k)

end OrbitParam

open OrbitParam in
theorem orbit_prime (b : Law d) : (equations (lawOrbit b)).IsPrime :=
  prime_of_parametrization ⟨b, lawOrbit_refl b⟩ (product b) scale (product_poly b)
    scale_poly (mem b) (onto b)

end FiniteHilbert
