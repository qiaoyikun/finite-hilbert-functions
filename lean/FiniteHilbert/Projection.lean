import FiniteHilbert.RestrictedProducts

/-!
# Quotients and specialization

The quotient by a power of the radical is defined on a fixed rank locus.
To compare specializations we choose a complement at the target and
transport the kernel by a polynomial family of endomorphisms.
-/

noncomputable section
open HilbertModality Module Matrix
namespace FiniteHilbert

variable {d m : ℕ} {β γ : Law d} {δ ε : Law m}

theorem scaled_orbit {t : ℂ} (ht : t ≠ 0) (β : Law d) : t • β ∈ lawOrbit β := by
  apply lawOrbit_symm
  refine ⟨LinearEquiv.smulOfUnit (Units.mk0 t ht),fun x y ↦ ?_⟩
  change t • (t • β x y) = β (t • x) (t • y)
  simp only [map_smul,LinearMap.smul_apply]

theorem zero_specialization (β : Law d) : Degenerates β 0 := by
  refine degenerates_of_curve (f := fun t ↦ t • β) ?_ (fun _ ht ↦ scaled_orbit ht _) (zero_smul _ _)
  intro i
  refine ⟨Polynomial.X * Polynomial.C (lawCoordinates β i),fun t ↦ ?_⟩
  simp only [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  rfl

/-- A surjective homomorphism inducing the quotient by the (n+1)-st power. -/
structure Projects (β : Law d) (δ : Law m) (n : ℕ) (p : Vec d →ₗ[ℂ] Vec m) : Prop where
  onto : Function.Surjective p
  mul : ∀ x y, p (β x y) = δ (p x) (p y)
  ker : LinearMap.ker p = powerFromOne β n

namespace Projects

variable {n : ℕ} {p : Vec d →ₗ[ℂ] Vec m}

theorem move (hp : Projects β δ n p) (hz : γ ∈ lawOrbit β) :
    ∃ q, Projects γ δ n q := by
  obtain ⟨g,hg⟩ := hz
  refine ⟨p.comp g.symm.toLinearMap, hp.onto.comp g.symm.surjective, ?_, ?_⟩
  · intro u v
    obtain ⟨x,rfl⟩ := g.surjective u
    obtain ⟨y,rfl⟩ := g.surjective v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hg, g.symm_apply_apply, hp.mul]
  rw [map_powers hg, ← hp.ker]
  ext x
  obtain ⟨x,rfl⟩ := g.surjective x
  rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, g.symm_apply_apply]
  constructor
  · exact fun h ↦ ⟨x,h,rfl⟩
  rintro ⟨y,hy,he⟩
  obtain rfl := g.injective (show g y = g x from he)
  exact hy

theorem extend_vector {x : Vec d} (hx : x ∈ powerFromOne γ n) :
    ∃ f : Law d → Vec d, (∀ i, PolyOn lawCoordinates (fun z ↦ f z i)) ∧
      f γ = x ∧ ∀ z, f z ∈ powerFromOne z n := by
  rw [LawSpace.power_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    exact ⟨fun z ↦ LawSpace.product z n w,
      LawSpace.poly_product (β := id) (PolyOn.coord _) n w, rfl, fun z ↦ by
        rw [LawSpace.power_eq_span]
        exact Submodule.subset_span ⟨w,rfl⟩⟩
  | zero =>
    exact ⟨fun _ ↦ 0,fun i ↦ PolyOn.const _ _,rfl,fun _ ↦ Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨f,hf,ef,mf⟩ := hx
    obtain ⟨g,hg,eg,mg⟩ := hy
    exact ⟨fun z ↦ f z+g z,fun i ↦ (hf i).add (hg i),congrArg₂ (· + ·) ef eg,
      fun z ↦ Submodule.add_mem _ (mf z) (mg z)⟩
  | smul c x _ hx =>
    obtain ⟨f,hf,ef,mf⟩ := hx
    exact ⟨fun z ↦ c • f z,fun i ↦ (PolyOn.const _ c).mul (hf i),
      congrArg (c • ·) ef,fun z ↦ Submodule.smul_mem _ c (mf z)⟩

theorem extend (hp : Projects γ ε n p) (s : Vec m →ₗ[ℂ] Vec d)
    (hs : ∀ y, p (s y) = y) :
    ∃ T : Law d → EndVec d, PolynomialOperator T ∧ T γ = LinearMap.id ∧
      ∀ z x, T z x - T z (s (p x)) ∈ powerFromOne z n := by
  let B := Pi.basisFun ℂ (Fin d)
  have hm (i : Fin d) : B i - s (p (B i)) ∈ powerFromOne γ n := by
    rw [← hp.ker, LinearMap.mem_ker,map_sub,hs,sub_self]
  choose f hf he hk using fun i ↦ extend_vector (hm i)
  let T := fun z ↦ s.comp p + B.constr ℂ (fun i ↦ f i z)
  have ht (z x) : T z x = s (p x) + ∑ i, x i • f i z := by
    simp only [T,LinearMap.add_apply,LinearMap.comp_apply]
    congr 1
    conv_lhs => rw [← B.sum_repr x]
    simp only [map_sum,map_smul,Basis.constr_basis,B,Pi.basisFun_repr]
  refine ⟨T,?_,?_,?_⟩
  · intro x j
    refine ((PolyOn.const _ (s (p x) j)).add (PolyOn.sum
      (f := fun z i ↦ x i * f i z j) fun i ↦ (PolyOn.const _ _).mul (hf i j))).congr ?_
    intro z
    simp only [ht,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  · apply B.ext
    intro i
    simp only [T,LinearMap.add_apply,LinearMap.comp_apply,Basis.constr_basis,he,
      LinearMap.id_apply,add_sub_cancel]
  intro z x
  rw [ht,ht,hs,add_sub_add_left_eq_sub]
  exact Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hk i z))
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hk i z))

variable (p : Vec d →ₗ[ℂ] Vec m) (s : Vec m →ₗ[ℂ] Vec d)

def divide (T : EndVec d) (z : Law d) : Law m :=
  let M := LinearMap.toMatrix' T
  let q := p.comp M.adjugate.toLin'
  M.det • ((LinearMap.compRight q).comp (z.comp (T.comp s))).compl₂ (T.comp s)

theorem divide_apply (T : EndVec d) (z : Law d) (x y : Vec m) :
    divide p s T z x y = (LinearMap.toMatrix' T).det •
      p ((LinearMap.toMatrix' T).adjugate.mulVec (z (T (s x)) (T (s y)))) := rfl

theorem divide_poly {T : Law d → EndVec d} (hT : PolynomialOperator T) :
    ∀ i, PolyOn lawCoordinates (fun z ↦ lawCoordinates (divide p s (T z) z) i) := by
  let M := fun z ↦ LinearMap.toMatrix' (T z)
  have hm : ∀ i j, PolyOn lawCoordinates (fun z ↦ M z i j) := by
    intro i j
    simp only [M, LinearMap.toMatrix'_apply]
    exact hT _ _
  rintro ⟨i,j,k⟩
  let u := s (basisVector i)
  let v := s (basisVector j)
  let w := fun z : Law d ↦ z (T z u) (T z v)
  have hw : ∀ i, PolyOn lawCoordinates (fun z ↦ w z i) :=
    PolyOn.law_apply (β := id) (u := fun z ↦ T z u) (v := fun z ↦ T z v)
      (PolyOn.coord _) (hT u) (hT v)
  have ha : ∀ i, PolyOn lawCoordinates (fun z ↦ (M z).adjugate.mulVec (w z) i) :=
    fun i ↦ PolyOn.sum (f := fun z j ↦ (M z).adjugate i j * w z j)
      fun j ↦ (PolyOn.adjugate hm i j).mul (hw j)
  exact (PolyOn.det hm).mul (PolyOn.linear_apply
    (u := fun z ↦ (M z).adjugate.mulVec (w z)) ha p k)

theorem divide_mem {z : Law d} {q : Vec d →ₗ[ℂ] Vec m}
    (hq : Projects z δ n q) (T : EndVec d)
    (ht : ∀ x, T x - T (s (p x)) ∈ powerFromOne z n) :
    Degenerates δ (divide p s T z) := by
  let M := LinearMap.toMatrix' T
  have he (x) : M.mulVec x = T x := by rw [← Matrix.toLin'_apply]; simp [M]
  by_cases hd : M.det = 0
  · have hz : divide p s T z = 0 := by
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      rw [divide_apply,show (LinearMap.toMatrix' T).det = 0 from hd,zero_smul]
      rfl
    rw [hz]
    exact zero_specialization δ
  let R := q.comp (T.comp s)
  have hr (x) : R (p x) = q (T x) := by
    have h := ht x
    rw [← hq.ker, LinearMap.mem_ker, map_sub, sub_eq_zero] at h
    exact h.symm
  have hi : Function.Injective T := fun x y h ↦ Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd))
    ((he x).trans (h.trans (he y).symm))
  have ho : Function.Surjective R := by
    intro y
    obtain ⟨x,rfl⟩ := hq.onto y
    obtain ⟨x,rfl⟩ := LinearMap.injective_iff_surjective.mp hi x
    exact ⟨p x, hr x⟩
  let e := LinearEquiv.ofBijective R ⟨LinearMap.injective_iff_surjective.mpr ho,ho⟩
  have ha (x : Vec d) : T (M.adjugate.mulVec x) = M.det • x := by
    rw [← he, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
  apply Degenerates.of_orbit
  apply lawOrbit_symm
  refine lawOrbit_trans (γ := M.det^2 • δ) ?_
    (lawOrbit_symm (scaled_orbit (pow_ne_zero 2 hd) δ))
  refine ⟨e, fun x y ↦ ?_⟩
  change R (divide p s T z x y) = M.det^2 • δ (q (T (s x))) (q (T (s y)))
  rw [divide_apply,map_smul,hr,ha,map_smul,hq.mul,smul_smul,pow_two]

end Projects
/-- Taking the quotient by a fixed power preserves degenerations whenever
the two quotients have the same dimension. -/
theorem Degenerates.quotient {p q : Vec d →ₗ[ℂ] Vec m} {n : ℕ}
    (h : Degenerates β γ) (hp : Projects β δ n p) (hq : Projects γ ε n q) :
    Degenerates δ ε := by
  obtain ⟨s,hse⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq.onto)
  have hs (x) : q (s x) = x := DFunLike.congr_fun hse x
  obtain ⟨T,hT,ht,hl⟩ := hq.extend s hs
  have hm : Set.MapsTo (fun z ↦ Projects.divide q s (T z) z) (lawOrbit β)
      (lawClosure (lawOrbit δ)) := by
    intro z hz
    obtain ⟨p',hp'⟩ := hp.move hz
    exact Projects.divide_mem q s hp' _ (hl z)
  have he : Projects.divide q s (T γ) γ = ε := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    rw [Projects.divide_apply, ht, LinearMap.toMatrix'_id, Matrix.det_one, Matrix.adjugate_one,
      Matrix.one_mulVec, LinearMap.id_apply, LinearMap.id_apply, hq.mul, hs, hs, one_smul]
  have hh := map_closure _ (Projects.divide_poly q s hT) hm h
  change Projects.divide q s (T γ) γ ∈ lawClosure (lawClosure (lawOrbit δ)) at hh
  rw [he] at hh
  exact mem_lawClosure.mpr fun a ha ↦ mem_lawClosure.mp hh a (by rwa [equations_closure])

end FiniteHilbert
