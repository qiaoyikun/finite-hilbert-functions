import FiniteHilbert.PolynomialTests
import FiniteHilbert.WordBasis
import HilbertModality.TernarySpan

/-! Common basis tools for the ternary and binary tables with a final string of ones. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert

namespace Words
open HilbertModality.Ternary

variable {ι : Type} [Fintype ι] {A : LocalModel} {x y z : A.carrier}
  {H : HF} {β : Law (radicalDim H)}

theorem models_triple (ha : HasHilbert A H) (g : Gen A x y z)
    (B : Basis ι ℂ (Vec (radicalDim H))) (f : Vec (radicalDim H) →ₗ[ℂ] A.carrier)
    (hx : x ∈ LinearMap.range f) (hy : y ∈ LinearMap.range f) (hz : z ∈ LinearMap.range f)
    (hb : ∀ i, f (B i) ∈ maximal A)
    (hm : ∀ i j, f (β (B i) (B j)) = f (B i)*f (B j)) : ModelsLaw A β := by
  apply models B f _ (by simp [ha.power_rank,radicalDim]) hm
  have he : LinearMap.range f = Submodule.span ℂ (Set.range (f ∘ B)) := by
    rw [LinearMap.range_eq_map, ← B.span_eq, Submodule.map_span, Set.range_comp]
  apply le_antisymm
  · rw [he, Submodule.span_le, powerSpace, pow_one]
    rintro _ ⟨i,rfl⟩
    exact hb i
  apply g.span ha.2.2.1 _ hx hy hz
  apply Submodule.mul_le.mp
  conv_lhs => rw [he, Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, rfl⟩
  exact ⟨_,hm i j⟩

theorem triple_write {R : Type} [CommRing R] {x y z u : R}
    (h : u ∈ Ideal.span ({x,y,z} : Set R)) : ∃ a b c, a*x+b*y+c*z = u := by
  obtain ⟨a,t,ht,rfl⟩ := Ideal.mem_span_insert.mp h
  obtain ⟨b,c,rfl⟩ := Ideal.mem_span_pair.mp ht
  exact ⟨a,b,c,add_assoc _ _ _⟩

omit [Fintype ι] in
theorem triple {m : ℕ} (B : Basis ι ℂ (Vec m))
    (f : Vec m →ₗ[ℂ] A.carrier) (hr : LinearMap.range f = powerSpace A 1)
    (u v w : Vec m) (h : ∀ i, f (B i) ∈ Ideal.span ({f u,f v,f w} : Set A.carrier)) :
    Gen A (f u) (f v) (f w) := by
  rw [powerSpace,pow_one] at hr
  have hm (p : Vec m) : f p ∈ maximal A := by
    have hp : f p ∈ LinearMap.range f := ⟨_,rfl⟩
    rw [hr] at hp
    exact hp
  refine ⟨hm _,hm _,hm _,?_⟩
  intro a ha
  have hh : LinearMap.range f ≤
      (Ideal.span ({f u,f v,f w} : Set A.carrier)).restrictScalars ℂ := by
    rw [LinearMap.range_eq_map,← B.span_eq,Submodule.map_span,Submodule.span_le]
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact h i
  rw [hr] at hh
  exact triple_write (hh ha)

end Words

namespace Spine

abbrev Idx (e : ℕ) (I : Type) := Fin e ⊕ I
abbrev Frame (e : ℕ) (I : Type) (m : ℕ) := Basis (Idx e I) ℂ (Vec m)

variable {e m n p q : ℕ} {I : Type} (B : Frame e I m)

def P (p : ℕ) : Vec m := if h : 0 < p ∧ p ≤ e then B (.inl ⟨p-1,by omega⟩) else 0

theorem P_basis (i : Fin e) : P B (i.val+1) = B (.inl i) := by
  rw [P,dif_pos ⟨by omega,i.isLt⟩]; rfl

theorem P_stop (h : e < p) : P B p = 0 := dif_neg (by omega)

theorem P_ne (he : 0 < e) : P B e ≠ 0 := by
  rw [P,dif_pos ⟨he,le_rfl⟩]
  exact B.ne_zero _

theorem frame [Fintype I] (h : e + Fintype.card I = m) : Nonempty (Frame e I m) :=
  ⟨(Pi.basisFun ℂ _).reindex (Fintype.equivOfCardEq (by simp [Idx,h])).symm⟩

def selected (k : ℕ) : Idx e I → Prop
  | .inl i => e < i.val+1+k
  | .inr _ => True

def K (k : ℕ) := Submodule.span ℂ (B '' {i | selected k i})

theorem K_mem (k : ℕ) (i : I) : B (.inr i) ∈ K B k :=
  Submodule.subset_span ⟨.inr i,trivial,rfl⟩

theorem K_le {k : ℕ} {V : Submodule ℂ (Vec m)}
    (hp : ∀ p, 0 < p → p ≤ e → e < p+k → P B p ∈ V) (hi : ∀ i, B (.inr i) ∈ V) :
    K B k ≤ V := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i|i,h,rfl⟩
  · rw [← P_basis B]
    exact hp _ (by omega) i.isLt h
  exact hi i

/-- A shift operator on the power basis which kills every side vector. -/
theorem kernel_of_shift {e m k : ℕ} {I : Type} (B : Frame e I m) (β : Law m) (hk' : 0 < k)
    (mul : ∀ i j, 0 < i → 0 < j → β (P B i) (P B j) = P B (i+j))
    (side : ∀ i, β (P B k) (B (.inr i)) = 0) :
    LinearMap.ker (β (P B k)) = K B k := by
  have hkill : K B k ≤ LinearMap.ker (β (P B k)) := by
    apply K_le
    · intro i hi _ hi'
      rw [LinearMap.mem_ker,mul _ _ hk' hi,P_stop B (by omega)]
    exact side
  apply le_antisymm _ hkill
  let R : EndVec m := B.constr ℂ (Sum.elim (fun i ↦ P B (i.val+1-k)) (fun _ ↦ 0))
  let T : EndVec m := LinearMap.id - R.comp (β (P B k))
  have hs : ⊤ ≤ (K B k).comap T := by
    rw [← B.span_eq,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap]
    by_cases hi : selected k i
    · have hk : B i ∈ K B k := Submodule.subset_span ⟨i,hi,rfl⟩
      have hm := hkill hk
      rw [LinearMap.mem_ker] at hm
      simpa only [T,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,hm,
        map_zero,sub_zero] using hk
    rcases i with i|i
    · simp only [selected] at hi
      have hl : k+(i.val+1) ≤ e := by omega
      have hp : β (P B k) (B (.inl i)) = P B (k+(i.val+1)) := by
        rw [← P_basis,mul _ _ hk' (by omega)]
      have hR : R (P B (k+(i.val+1))) = B (.inl i) := by
        rw [P,dif_pos ⟨by omega,hl⟩]
        simp only [R,Basis.constr_basis,Sum.elim_inl]
        rw [show k+(i.val+1)-1+1-k = i.val+1 by omega,P_basis]
      simp only [T,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,hp,hR,sub_self,
        Submodule.zero_mem]
    exact False.elim (hi trivial)
  intro u hu
  have ht : T u ∈ K B k := hs Submodule.mem_top
  rw [LinearMap.mem_ker] at hu
  simpa only [T,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,hu,
    map_zero,sub_zero] using ht

/-- From the k-th power on, only powers of x remain. -/
structure Tail (β : Law m) (k : ℕ) : Prop where
  pos : 1 ≤ k
  comm : ∀ v w, β v w = β w v
  prod : ∀ i j, 0 < i → 0 < j → β (P B i) (P B j) = P B (i+j)
  side : ∀ i, k ≤ i → ∀ j, β (P B i) (B (.inr j)) = 0
  span : powerFromOne β (k-1) ≤ Submodule.span ℂ (P B '' {i | k ≤ i})

namespace Tail

variable {B} {β γ : Law m} {k : ℕ} (h : Tail B β k)
include h

theorem powerTest (n : ℕ) :
    PowerTest (P B 1) n β = P B (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [PowerTest,ih,h.prod _ _ (by omega) (by omega),Nat.add_comm 1]

theorem kill (p : ℕ) (hp : k ≤ p) : K B k ≤ LinearMap.ker (β (P B p)) := by
  apply K_le
  · intro i hi _ hi'
    rw [LinearMap.mem_ker,h.prod _ _ (h.pos.trans hp) hi,P_stop B (by omega)]
  exact h.side p hp

theorem annihilate (u : Vec m) (hu : u ∈ powerFromOne β (k-1)) : K B k ≤ LinearMap.ker (β u) := by
  intro v hv
  rw [LinearMap.mem_ker,h.comm]
  suffices Submodule.span ℂ (P B '' {i | k ≤ i}) ≤ LinearMap.ker (β v) from this (h.span hu)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker,h.comm]
  exact h.kill i hi hv

theorem kernel : LinearMap.ker (β (PowerTest (P B 1) (k-1) β)) = K B k := by
  rw [h.powerTest,Nat.sub_add_cancel h.pos]
  exact kernel_of_shift B β h.pos h.prod (h.side k le_rfl)

theorem lift (h' : Tail B γ k) {y : Vec m} (hy : y ∈ K B k) :
    ∃ F : Law m → Vec m, PolyVector F ∧ F γ = y ∧
      ∀ z (g : Vec m ≃ₗ[ℂ] Vec m), (∀ a b, g (β a b) = z (g a) (g b)) →
        ∃ v ∈ K B k, g v = F z :=
  lift_vector _ _ _ _ _ h.annihilate h'.kernel hy

end Tail
end Spine
end FiniteHilbert
