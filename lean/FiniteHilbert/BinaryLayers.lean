import HilbertModality.BinaryPowers

/-!
# Independence on a binary plateau

The argument works with ideals and their ordinary powers. A principal
ideal has at most one generator on the corresponding graded layer.
-/

noncomputable section
open HilbertModality HilbertModality.Binary Module
namespace FiniteHilbert.Binary

variable {A : LocalModel} {x y u v p q : A.carrier} {i : ℕ}

theorem rank_le_one (hx : x ∈ maximal A^i)
    (h : maximal A^i ≤ Ideal.span {x} ⊔ maximal A^(i+1)) : layerRank A i ≤ 1 := by
  let U := powerSpace A i
  let K := (powerSpace A (i+1)).comap U.subtype
  let X : U := ⟨x,hx⟩
  apply finrank_le_one (K.mkQ X)
  intro t
  obtain ⟨z,rfl⟩ := K.mkQ_surjective t
  obtain ⟨u,hu,w,hw,he⟩ := Submodule.mem_sup.mp (h z.property)
  obtain ⟨p,rfl⟩ := Ideal.mem_span_singleton.mp hu
  obtain ⟨c,hc⟩ := A.sub_scalar_mem p
  refine ⟨c,?_⟩
  rw [← map_smul]
  symm
  apply (Submodule.Quotient.eq K).mpr
  change z.val - c • x ∈ maximal A^(i+1)
  rw [Algebra.smul_def, ← he]
  convert Submodule.add_mem _ (Ideal.mul_mem_mul hx hc) hw using 1
  ring

theorem independent_aux (hy : y ∈ maximal A^i)
    (hw : ∀ z ∈ maximal A^i, ∃ a b, a*x + b*y = z)
    (hr : layerRank A i = 2)
    (he : u*x + v*y ∈ maximal A^(i+1)) : u ∈ maximal A := by
  change ¬ IsUnit u
  intro hu
  let J := Ideal.span {y} ⊔ maximal A^(i+1)
  have hY : y ∈ J := Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
  have hX : x ∈ J := by
    apply (J.unit_mul_mem_iff_mem hu).mp
    exact (J.add_mem_iff_left (Ideal.mul_mem_left _ v hY)).mp (Submodule.mem_sup_right he)
  have hj : maximal A^i ≤ J := by
    intro z hz
    obtain ⟨a,b,rfl⟩ := hw z hz
    exact J.add_mem (J.mul_mem_left _ hX) (J.mul_mem_left _ hY)
  have := rank_le_one hy hj
  omega

theorem independent (hx : x ∈ maximal A^i) (hy : y ∈ maximal A^i)
    (hw : ∀ z ∈ maximal A^i, ∃ a b, a*x + b*y = z)
    (hr : layerRank A i = 2)
    (he : u*x + v*y ∈ maximal A^(i+1)) : u ∈ maximal A ∧ v ∈ maximal A := by
  refine ⟨independent_aux hy hw hr he,
    independent_aux (v := u) hx ?_ hr (by rwa [add_comm (v*y)])⟩
  intro z hz
  obtain ⟨a,b,he⟩ := hw z hz
  exact ⟨b,a,(add_comm _ _).trans he⟩

theorem primitive (g : Gen A x y) (hr : layerRank A 1 = 2) : y ∉ maximal A^2 := by
  intro hy
  have hm := independent (i := 1) (x := x) (y := y) (u := 0) (v := 1)
    (by simpa using g.left) (by simpa using g.right) (by simpa only [pow_one] using g.write)
    hr (by simpa using hy)
  exact hm.2 isUnit_one

theorem exponent_ge_two {k : ℕ} (g : Gen A x y) (hr : layerRank A 1 = 2)
    (he : y^2 = x^k) : 2 ≤ k := by
  have hx := Ideal.pow_mem_pow g.right 2
  rw [he] at hx
  by_contra! hl
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · rw [pow_zero] at hx
    have hu : (1 : A.carrier) ∈ maximal A := Ideal.pow_le_self (by decide : 2 ≠ 0) hx
    exact hu isUnit_one
  rw [pow_one] at hx
  exact primitive g.swap hr hx

theorem layer_pair (g : Gen A x y) (hd : Direction A x)
    (hr : layerRank A (i+1) = 2)
    (he : u*x^(i+1) + v*(x^i*y) ∈ maximal A^(i+2)) :
    u ∈ maximal A ∧ v ∈ maximal A := by
  refine independent (Ideal.pow_mem_pow g.left _) (Ideal.mul_mem_mul
    (Ideal.pow_mem_pow g.left _) g.right) ?_ hr he
  intro z hz
  rw [hd.powers] at hz
  obtain ⟨a,ha,rfl⟩ := Ideal.mem_span_singleton_mul.mp hz
  obtain ⟨p,q,rfl⟩ := g.write _ ha
  exact ⟨p,q,by rw [pow_succ]; ring⟩

variable {z : A.carrier} {k r : ℕ}

theorem square_direction (g : Gen A x y) (hk : 2 ≤ k) (he : y^2 = x^k) :
    Direction A x := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact direction g ⟨x^(l+1), by rw [pow_succ]; exact Ideal.mul_mem_left _ _ g.left,
    by rw [he, pow_succ' x (l+1)]⟩

/-- A term u x^r of unit coefficient cannot be the first pure term of a
primitive element squaring to order higher than k. -/
theorem raise_step (g : Gen A x y) (hk : 2 ≤ k) (he : y^2 = x^k)
    (hp : z ∉ maximal A^2) (hz : z^2 ∈ maximal A^(k+1))
    (h1 : 1 ≤ r) (hr : r < k) (hl : layerRank A (r+1) = 2)
    (hw : u*x^r+v*y = z) : u ∈ maximal A := by
  have hm : (u^2*x^(r-1)+v^2*x^(k-(r+1)))*x^(r+1) + (2*u*v)*(x^r*y) ∈
      maximal A^(r+2) := by
    have eq : (u^2*x^(r-1)+v^2*x^(k-(r+1)))*x^(r+1) + (2*u*v)*(x^r*y) = z^2 := by
      rw [add_mul, mul_assoc, mul_assoc (v^2), ← pow_add, ← pow_add,
        Nat.sub_add_cancel hr, show r-1+(r+1) = r*2 by omega, pow_mul, ← he, ← hw]
      ring
    exact eq.symm ▸ (Ideal.pow_le_pow_right (by omega : r+2 ≤ k+1) hz)
  obtain ⟨h₁,h₂⟩ := layer_pair g (square_direction g hk he) hl hm
  change ¬ IsUnit u
  intro hu
  have hv : v ∈ maximal A := ((maximal A).unit_mul_mem_iff_mem
    ((unit_two A).mul hu)).mp h₂
  by_cases h : r = 1
  · subst r
    rw [Nat.sub_self, pow_zero, mul_one] at h₁
    have ht : v^2*x^(k-(1+1)) ∈ maximal A :=
      Ideal.mul_mem_right _ _ (by rw [pow_two]; exact Ideal.mul_mem_left _ _ hv)
    exact ((maximal A).add_mem_iff_left ht).mp h₁ (hu.pow 2)
  apply hp
  rw [← hw]
  refine Submodule.add_mem _ (Ideal.mul_mem_left _ _
    (Ideal.pow_le_pow_right (by omega : 2 ≤ r) (Ideal.pow_mem_pow g.left _))) ?_
  rw [pow_two]
  exact Ideal.mul_mem_mul hv g.right

theorem raise_to (g : Gen A x y) (hk : 2 ≤ k) (he : y^2 = x^k)
    (h0 : z ∈ maximal A) (hp : z ∉ maximal A^2) (hz : z^2 ∈ maximal A^(k+1))
    (h1 : 1 ≤ r) (hr : r ≤ k) (hl : ∀ i, 1 ≤ i → i < r → layerRank A (i+1) = 2) :
    ∃ u v : A.carrier, u*x^r+v*y = z := by
  induction r,h1 using Nat.le_induction with
  | base => simpa only [pow_one] using g.write _ h0
  | succ r h1 ih =>
    obtain ⟨u,v,hw⟩ := ih (by omega) fun i hi hi' ↦ hl i hi (by omega)
    have hu := raise_step g hk he hp hz h1 hr (hl r h1 (by omega)) hw
    obtain ⟨a,b,rfl⟩ := g.write _ hu
    exact ⟨a,v+b*x^r,by rw [← hw,pow_succ]; ring⟩

theorem unit_y (g : Gen A x y) (hp : z ∉ maximal A^2)
    (hr : 2 ≤ r) (hw : u*x^r+v*y = z) : IsUnit v := by
  by_contra hv
  apply hp
  rw [← hw]
  refine Submodule.add_mem _ (Ideal.mul_mem_left _ _
    (Ideal.pow_le_pow_right hr (Ideal.pow_mem_pow g.left _))) ?_
  rw [pow_two]
  exact Ideal.mul_mem_mul (show v ∈ maximal A from hv) g.right

/-- The existence of a primitive z with z² in the (k+1)-st radical power
separates the two sides of the k-th step of the chain. -/
theorem order_obstruction (g : Gen A x y) (hk : 2 ≤ k) (he : y^2 = x^k)
    (hl : ∀ i, 1 ≤ i → i < k → layerRank A (i+1) = 2)
    (h0 : z ∈ maximal A) (hp : z ∉ maximal A^2) (hz : z^2 ∈ maximal A^(k+1)) :
    False := by
  obtain ⟨u,v,hw⟩ := raise_to g hk he h0 hp hz (r := k) (by omega) le_rfl hl
  have hv := unit_y g hp hk hw
  have hu : u*x^k ∈ maximal A^k := Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow g.left _)
  have ht : v*y ∈ maximal A := Ideal.mul_mem_left _ _ g.right
  have hs : z^2-(u*x^k)*(z+v*y) ∈ maximal A^(k+1) :=
    Submodule.sub_mem _ hz (Ideal.mul_mem_mul hu ((maximal A).add_mem h0 ht))
  rw [show z^2-(u*x^k)*(z+v*y) = v^2*y^2 by rw [← hw]; ring, he] at hs
  have hx := ((maximal A^(k+1)).unit_mul_mem_iff_mem (hv.pow 2)).mp hs
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hk
  have ht := layer_pair (u := 1) (v := 0) g (square_direction g (by omega) he)
    (hl (l+1) (by omega) (by omega)) (by simpa using hx)
  exact ht.1 isUnit_one

/-- On the V chain the last mixed word vanishes. Even though the last
layer has dimension one, the last pure coefficient is still detectable. -/
theorem end_obstruction (g : Gen A x y) (hk : 3 ≤ k) (he : y^2 = x^k)
    (hl : ∀ i, 1 ≤ i → i < k-1 → layerRank A (i+1) = 2)
    (hm : x^(k-1)*y = 0) (hx : x^k ∉ maximal A^(k+1))
    (h0 : z ∈ maximal A) (hp : z ∉ maximal A^2) (hz : z^2 ∈ maximal A^(k+1)) :
    False := by
  obtain ⟨u,v,hw⟩ := raise_to g (by omega) he h0 hp hz (by omega) (by omega) hl
  have hv := unit_y g hp (by omega) hw
  have hu : (u*x^(k-1))^2 ∈ maximal A^(k+1) := by
    rw [mul_pow, ← pow_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right
      (by omega : k+1 ≤ (k-1)*2) (Ideal.pow_mem_pow g.left _))
  have hs := Submodule.sub_mem _ hz hu
  rw [show z^2-(u*x^(k-1))^2 = v^2*y^2 by
    rw [← hw]; linear_combination 2*u*v*hm, he] at hs
  exact hx (((maximal A^(k+1)).unit_mul_mem_iff_mem (hv.pow 2)).mp hs)

end FiniteHilbert.Binary
