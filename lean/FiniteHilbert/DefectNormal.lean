import FiniteHilbert.DefectModels

/-!
# Seven representatives

Use the companion's generator normalization, keeping track of the terms
which can be absorbed by a quadratic change of an active variable.
The indices increase from the closed to the dense orbit.
-/

noncomputable section
open HilbertModality HilbertModality.Ternary Module
namespace FiniteHilbert.Eleven

open HilbertModality.Ternary.Defect

def rep (n : Fin 7) : Coeff :=
  match n.val with
  | 0 => ⟨0,0,0,0,0⟩
  | 1 => ⟨0,0,1,0,0⟩
  | 2 => ⟨0,0,0,1,0⟩
  | 3 => ⟨0,0,1,1,0⟩
  | 4 => ⟨1,0,0,0,0⟩
  | 5 => ⟨1,0,0,0,1⟩
  | _ => ⟨1,1,0,0,0⟩

variable {A : LocalModel} {x y z p : A.carrier} {a c d t : ℂ}
local notation "φ" => algebraMap ℂ A.carrier

theorem absorb (hn : maximal A^4 = ⊥) (h : Gen A x y z) (ht : t ≠ 0)
    (hp : p ∈ maximal A^2) : ∃ X, Gen A X y z ∧ X^2 = φ (t^2)*x^2-x*p := by
  let s := φ (-1/(2*t))
  have hs : 2*φ t*s = -1 := by
    simpa only [map_mul,map_ofNat,map_neg,map_one] using
      congrArg φ (show (2 : ℂ)*t*(-1/(2*t)) = -1 by field_simp)
  refine ⟨_,perturb hn (h.scale ((isUnit_iff_ne_zero.mpr ht).map φ))
    (Ideal.mul_mem_left _ s hp),?_⟩
  rw [map_pow]
  linear_combination s^2*vanish hn hp hp + x*p*hs

theorem adjust (hn : maximal A^4 = ⊥) (h : Gen A x y z) (hp : p ∈ maximal A^2) :
    ∃ X, Gen A X y z ∧ X^2 = x^2-x*p := by
  simpa using absorb hn h one_ne_zero hp

theorem pure (ha : Bit a) (hc : Bit c) (h : Pres A ⟨0,0,a,c,0⟩) :
    ∃ n, Pres A (rep n) := by
  rcases ha with rfl|rfl <;> rcases hc with rfl|rfl
  · exact ⟨0,h⟩
  · exact ⟨2,h⟩
  · exact ⟨1,h⟩
  exact ⟨3,h⟩

theorem high (h : Gen A x y z)
    (he : x^2 + y^2 = φ d*z^3) (hd : Bit d) : ∃ n, Pres A (rep n) := by
  rcases hd with rfl|rfl
  · exact ⟨4,_,_,_,h,by simpa [Eqn,rep] using he⟩
  exact ⟨5,_,_,_,h,by simpa [Eqn,rep] using he⟩

theorem normal (ha : HasHilbert A H) : ∃ n, Pres A (rep n) := by
  have hn : maximal A^4 = ⊥ := ha.2.2.1
  obtain ⟨i,j,a,c,d,x,y,z,hi,hj,ha,hc,hd,g,he⟩ := Defect.normal ha
  rcases hi with rfl|rfl
  · rcases hj with rfl|rfl
    · have hf : Form A a 0 c d := ⟨x,y,z,g,by simpa using he⟩
      obtain ⟨i,k,hi,hk,x',y',z',g',h'⟩ := hf.reduce
      exact pure hi hk ⟨_,_,_,g',by simpa [Eqn] using h'⟩
    have hp : 3*φ c*y*z+φ d*z^2 ∈ maximal A^2 := by
      refine Submodule.add_mem _ ?_ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow g.right 2))
      rw [pow_two]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ g.mid) g.right
    obtain ⟨Z,hZ,hz⟩ := adjust hn g.flip.swap hp
    apply high hZ.swap _ ha
    simp only [map_one,map_zero] at he
    linear_combination he + hz
  have hp : φ a*y^2 + 3*φ c*z^2 ∈ maximal A^2 := Submodule.add_mem _
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow g.mid 2))
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow g.right 2))
  obtain ⟨Y,hY,hy⟩ := adjust hn g.swap hp
  rcases hj with rfl|rfl
  · apply high hY.swap _ hd
    simp only [map_one,map_zero] at he
    linear_combination he + hy
  obtain ⟨Z,hZ,hz⟩ := adjust hn hY.swap.flip.swap
    (Ideal.mul_mem_left _ (φ d) (Ideal.pow_mem_pow g.right 2))
  refine ⟨6,_,_,_,hZ.swap.flip,?_⟩
  simp [Eqn,rep] at he ⊢
  linear_combination he + hy + hz

variable (B : Frame)

def table (i : Fin 7) := law B (rep i)

theorem mem (C : Coeff) : law B C ∈ X H := by
  have ha : Admissible H := admissible_templates (.inl (by unfold FiniteTemplate; decide))
  obtain ⟨A,hA⟩ := ha.realizable
  obtain ⟨i,hi⟩ := normal hA
  exact mem_of_one B _ (ModelsLaw.mem_X (hi.models B hA) hA) C

theorem cover (β) (h : β ∈ X H) : ∃ i, β ∈ lawOrbit (table B i) := by
  obtain ⟨A,ha,hm⟩ := (lawRealization _).2.1 _ h
  obtain ⟨i,w⟩ := normal ha
  exact ⟨i,(isomorphic_iff_lawOrbit (w.models B ha) hm).mp ⟨AlgEquiv.refl⟩⟩

end FiniteHilbert.Eleven
