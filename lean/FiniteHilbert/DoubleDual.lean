import FiniteHilbert.OneLayer
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.Algebra.CharP.Two

/-!
# The endpoint of the characteristic-free assertion

The double dual numbers k[u,v]/(u²,v²) have Hilbert function (1,2,1).
In characteristic two every element of the radical has square zero,
although the square of the radical is a nonzero principal ideal.
-/

noncomputable section
open IsLocalRing TrivSqZeroExt Module
namespace FiniteHilbert.DoubleDual

abbrev D (k : Type*) := TrivSqZeroExt k k
def A (k : Type*) := D (D k)

variable {k : Type*} [Field k]

instance commRing : CommRing (A k) := inferInstanceAs (CommRing (D (D k)))
instance nontrivial : Nontrivial (A k) := inferInstanceAs (Nontrivial (D (D k)))
instance algebra : Algebra k (A k) := inferInstanceAs (Algebra k (D (D k)))

theorem unit (a : A k) : IsUnit a ↔ a.fst.fst ≠ 0 := by
  change IsUnit (show D (D k) from a) ↔ _
  rw [isUnit_iff_isUnit_fst,isUnit_iff_isUnit_fst,isUnit_iff_ne_zero]

@[simp] theorem fst_product (a b : A k) : (a*b).fst = a.fst*b.fst := rfl
@[simp] theorem snd_product (a b : A k) :
    (a*b).snd = a.fst*b.snd + a.snd*b.fst := rfl
@[simp] theorem fst_scalar (c : k) (a : A k) : (c • a).fst = c • a.fst := rfl
@[simp] theorem snd_scalar (c : k) (a : A k) : (c • a).snd = c • a.snd := rfl

scoped instance localRing : IsLocalRing (A k) where
  isUnit_or_isUnit_of_add_one {a b} h := by
    simp only [unit]
    have e : a.fst.fst + b.fst.fst = 1 := congrArg (fun x : A k ↦ x.fst.fst) h
    by_cases ha : a.fst.fst = 0
    · exact .inr (by rw [ha,zero_add] at e; exact e.symm ▸ one_ne_zero)
    exact .inl ha

abbrev m (k : Type*) [Field k] := maximalIdeal (A k)

theorem mem (a : A k) : a ∈ m k ↔ a.fst.fst = 0 := by
  simp [m,mem_maximalIdeal,mem_nonunits_iff,unit]

def u (k : Type*) [Field k] : A k := inl (inr 1)
def v (k : Type*) [Field k] : A k := inr 1
def w (k : Type*) [Field k] : A k := inr (inr 1)

theorem product (a b : A k) (ha : a ∈ m k) (hb : b ∈ m k) :
    a*b = (a.fst.snd*b.snd.fst + a.snd.fst*b.fst.snd) • w k := by
  rw [mem] at ha hb
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp [w,ha,hb,op_smul_eq_mul,smul_eq_mul]

theorem square (k : Type*) [Field k] : m k ^ 2 = Ideal.span {w k} := by
  rw [sq]
  have hu : u k ∈ m k := (mem _).mpr rfl
  have hv : v k ∈ m k := (mem _).mpr rfl
  apply le_antisymm (Ideal.mul_le.mpr ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  · intro a ha b hb
    rw [product a b ha hb,Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  have hw := Ideal.mul_mem_mul hu hv
  rwa [product _ _ hu hv,show (u k).fst.snd * (v k).snd.fst + (u k).snd.fst * (v k).fst.snd = 1
    by simp [u,v],one_smul] at hw

theorem cube (k : Type*) [Field k] : m k ^ 3 = ⊥ := by
  rw [pow_succ,square,eq_bot_iff]
  refine (Ideal.span_singleton_mul_le_iff (x := w k) (I := m k) (J := ⊥)).mpr ?_
  intro a ha
  rw [product (w k) a ((mem _).mpr rfl) ha]
  simp [w]

theorem all_squares_zero [CharP k 2] (a : A k) (ha : a ∈ m k) : a^2 = 0 := by
  rw [sq,product _ _ ha ha,mul_comm a.snd.fst a.fst.snd,CharTwo.add_self_eq_zero,zero_smul]

theorem w_ne_zero (k : Type*) [Field k] : w k ≠ 0 := by
  intro h
  exact one_ne_zero (α := k) (congrArg (fun x : A k ↦ x.snd.snd) h)

theorem mem_square (a : A k) :
    a ∈ m k ^ 2 ↔ a.fst = 0 ∧ a.snd.fst = 0 := by
  rw [square]
  erw [Ideal.mem_span_singleton (x := a) (y := w k)]
  constructor
  · rintro ⟨z,rfl⟩
    simp [w,smul_eq_mul,op_smul_eq_mul]
  rintro ⟨ha,hb⟩
  refine ⟨inl (inl a.snd.snd),?_⟩
  apply TrivSqZeroExt.ext
  · simpa [w] using ha
  apply TrivSqZeroExt.ext <;> simp [w,smul_eq_mul,op_smul_eq_mul,hb]

def ringBasis (k : Type*) [Field k] : A k ≃ₗ[k] (k × k) × (k × k) where
  toFun a := ((a.fst.fst,a.fst.snd),(a.snd.fst,a.snd.snd))
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

scoped instance finite (k : Type*) [Field k] : FiniteDimensional k (A k) :=
  Module.Finite.of_surjective (ringBasis k).symm.toLinearMap (ringBasis k).symm.surjective

abbrev subspace (I : Ideal (A k)) := Submodule.restrictScalars k I

def firstBasis (k : Type*) [Field k] : subspace (m k) ≃ₗ[k] k × k × k where
  toFun a := (a.val.fst.snd,a.val.snd.fst,a.val.snd.snd)
  invFun z := ⟨((0,z.1),z.2),(mem _).mpr rfl⟩
  left_inv a := Subtype.ext (TrivSqZeroExt.ext
    (TrivSqZeroExt.ext ((mem _).mp a.property).symm rfl) rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def secondBasis (k : Type*) [Field k] : subspace (m k ^ 2) ≃ₗ[k] k where
  toFun a := a.val.snd.snd
  invFun z := ⟨inr (inr z),(mem_square _).mpr ⟨rfl,rfl⟩⟩
  left_inv a := Subtype.ext (TrivSqZeroExt.ext
    ((mem_square _).mp a.property).1.symm
    (TrivSqZeroExt.ext ((mem_square _).mp a.property).2.symm rfl))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open PrincipalLayer

private theorem three_layers {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    [FiniteDimensional K R] (I : Ideal R) (h₃ : I^3 = ⊥) (hd : finrank K R = 4)
    (h₁ : finrank K (Submodule.restrictScalars K I) = 3)
    (h₂ : finrank K (Submodule.restrictScalars K (I ^ 2)) = 1) :
    layer K ⊤ I = 1 ∧ layer K I (I ^ 2) = 2 ∧
    layer K (I ^ 2) (I ^ 3) = 1 ∧ I ^ 3 = ⊥ := by
  have ha := layer_add K (show I ≤ (⊤ : Ideal R) from le_top)
  have hb := layer_add K (show I ^ 2 ≤ I by rw [sq]; exact Ideal.mul_le_left)
  have hc := layer_add K (show I ^ 3 ≤ I ^ 2 from Ideal.pow_le_pow_right (by decide))
  have ht : finrank K (Submodule.restrictScalars K (⊤ : Ideal R)) = 4 :=
    (finrank_top K R).trans hd
  have hz : finrank K (Submodule.restrictScalars K (I^3)) = 0 := by
    rw [h₃]
    exact finrank_bot K R
  exact ⟨by omega,by omega,by omega,h₃⟩

theorem hilbert (k : Type*) [Field k] :
    layer (R := A k) k ⊤ (m k) = 1 ∧ layer (R := A k) k (m k) (m k ^ 2) = 2 ∧
    layer (R := A k) k (m k ^ 2) (m k ^ 3) = 1 ∧ m k ^ 3 = ⊥ := by
  have hd : finrank k (A k) = 4 := by
    rw [(ringBasis k).finrank_eq]
    simp [Module.finrank_prod]
  have h₁ : finrank k (subspace (m k)) = 3 := by
    rw [(firstBasis k).finrank_eq]
    simp [Module.finrank_prod]
  have h₂ : finrank k (subspace (m k ^ 2)) = 1 :=
    (secondBasis k).finrank_eq.trans (Module.finrank_self k)
  exact three_layers (K := k) (R := A k) (m k) (cube k) hd h₁ h₂

theorem endpoint (k : Type*) [Field k] [CharP k 2] :
    layer (R := A k) k (m k ^ 2) (m k ^ 3) = 1 ∧ m k ^ 3 = ⊥ ∧ m k ^ 2 ≠ ⊥ ∧
    ¬ ∃ x ∈ m k, m k ^ 2 = Ideal.span {x^2} := by
  have hn : m k ^ 2 ≠ ⊥ := by
    rw [square]
    exact mt Ideal.span_singleton_eq_bot.mp (w_ne_zero k)
  refine ⟨(hilbert k).2.2.1,cube k,hn,?_⟩
  rintro ⟨x,hx,he⟩
  exact hn (he.trans (Ideal.span_singleton_eq_bot.mpr (all_squares_zero x hx)))

/-- Even in characteristic zero the terminal product need not be a pure
square. This is the boundary case d = e of the product formula. -/
theorem not_pure (k : Type*) [Field k] :
    ¬ ∃ (g : A k) (L : A k → k), ∀ a ∈ m k, ∀ b ∈ m k, a*b = (L a * L b) • g := by
  rintro ⟨g,L,h⟩
  have hu : u k ∈ m k := (mem _).mpr rfl
  have hv : v k ∈ m k := (mem _).mpr rfl
  have hz := h _ hu _ hu
  have he := h _ hu _ hv
  rw [product _ _ hu hu] at hz
  rw [product _ _ hu hv] at he
  have hu1 : (u k).fst.snd * (u k).snd.fst + (u k).snd.fst * (u k).fst.snd = 0 := by
    simp [u]
  have huv : (u k).fst.snd * (v k).snd.fst + (u k).snd.fst * (v k).fst.snd = 1 := by
    simp [u,v]
  rw [hu1,zero_smul] at hz
  rw [huv,one_smul] at he
  apply w_ne_zero k
  rw [he]
  rcases smul_eq_zero.mp hz.symm with hh|rfl
  · rw [eq_zero_of_mul_self_eq_zero hh,zero_mul,zero_smul]
  exact smul_zero _

end FiniteHilbert.DoubleDual
