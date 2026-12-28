import FiniteHilbert.MonomialWeight
import FiniteHilbert.WordBasis

/-!
# A basis adapted to all radical powers

Read each nonempty monomial as a vector in the radical. Retain it
exactly when it is independent of the words of greater weight.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Monomial

variable {n d e : ℕ} {β : Law d}

structure Alphabet (n e : ℕ) (β : Law d) where
  read : Word n → Vec d
  empty : read 0 = 0
  mul : ∀ u v, u ≠ 0 → v ≠ 0 → read (u+v) = β (read u) (read v)
  cutoff : ∀ u, e < u.card → read u = 0
  spans : ⊤ ≤ Submodule.span ℂ (Set.range read)

namespace Alphabet

variable (A : Alphabet n e β) {u v : Word n}

def later (u : Word n) : Submodule ℂ (Vec d) :=
  Submodule.span ℂ (A.read '' {v | weight e u < weight e v})

def standard (u : Word n) : Prop := A.read u ∉ A.later u

abbrev Index := {u : Word n // A.standard u}

theorem nonzero (hu : A.standard u) : A.read u ≠ 0 :=
  fun h ↦ hu (h ▸ (show (0 : Vec d) ∈ A.later u from zero_mem _))

theorem positive (hu : A.standard u) : u ≠ 0 := by
  rintro rfl
  exact A.nonzero hu A.empty

theorem degree (hu : A.standard u) : u.card ≤ e :=
  le_of_not_gt fun h ↦ A.nonzero hu (A.cutoff _ h)

theorem divisor (hu : u ≠ 0) (hv : v ≠ 0) (h : A.standard (u+v)) :
    A.standard v := by
  intro he
  apply h
  rw [A.mul _ _ hu hv]
  have hs : A.later v ≤ (A.later (u+v)).comap (β (A.read u)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    change β (A.read u) (A.read w) ∈ A.later (u+v)
    by_cases hz : w = 0
    · rw [hz,A.empty,map_zero]
      exact zero_mem _
    rw [← A.mul _ _ hu hz]
    exact Submodule.subset_span ⟨u+w,by
      change weight e (u+v) < weight e (u+w)
      rw [weight_add,weight_add]
      exact Nat.add_lt_add_left hw _,rfl⟩
  exact hs he

def vec (i : A.Index) : Vec d := A.read i.val

def wt (i : A.Index) : ℕ := weight e i.val

def deg (i : A.Index) : ℕ := i.val.card - 1

theorem wt_injective : Function.Injective A.wt :=
  fun i j h ↦ Subtype.ext (weight_injective (A.degree i.property) (A.degree j.property) h)

theorem independent : LinearIndependent ℂ A.vec := by
  classical
  apply linearIndependent_iff'.mpr
  intro s f he i hi
  by_contra hn
  obtain ⟨a,ha,hm⟩ := Finset.exists_min_image (s.filter (fun j ↦ f j ≠ 0))
    A.wt ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨ha,hf⟩ := Finset.mem_filter.mp ha
  have hv : ∑ j ∈ s.erase a, f j • A.vec j ∈ A.later a.val := by
    apply Submodule.sum_mem
    intro j hj
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    by_cases hz : f j = 0
    · rw [hz,zero_smul]; exact zero_mem _
    have hlt := lt_of_le_of_ne (hm j (Finset.mem_filter.mpr ⟨hj,hz⟩))
      (fun e ↦ hne (A.wt_injective e.symm))
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.val,hlt,rfl⟩)
  rw [Finset.sum_erase_eq_sub ha,he,zero_sub,neg_mem_iff] at hv
  exact a.property ((Submodule.smul_mem_iff _ hf).mp hv)

theorem reduce (u : Word n) :
    A.read u ∈ Submodule.span ℂ (A.vec '' {i | weight e u ≤ A.wt i}) := by
  let M := (e+2)^n * (e+1)
  induction m : M - weight e u using Nat.strong_induction_on generalizing u with
  | h m ih =>
    by_cases hb : u.card ≤ e
    · by_cases hu : A.standard u
      · exact Submodule.subset_span ⟨⟨u,hu⟩,show weight e u ≤ weight e u from le_rfl,rfl⟩
      have hv : A.read u ∈ A.later u := not_not.mp hu
      have hh : weight e u < M := weight_bound hb
      refine (Submodule.span_le.mpr ?_ : A.later u ≤ _) hv
      rintro _ ⟨v,(hlt : weight e u < weight e v),rfl⟩
      exact Submodule.span_mono (Set.image_mono (show {i | weight e v ≤ A.wt i} ⊆
        {i | weight e u ≤ A.wt i} from fun _ hj ↦ hlt.le.trans hj))
        (ih (M - weight e v) (by omega) v rfl)
    rw [A.cutoff _ (lt_of_not_ge hb)]
    exact zero_mem _

theorem spanning : ⊤ ≤ Submodule.span ℂ (Set.range A.vec) := by
  apply A.spans.trans
  apply Submodule.span_le.mpr
  rintro _ ⟨u,rfl⟩
  exact Submodule.span_mono (Set.image_subset_range _ _) (A.reduce u)

def basis : Basis A.Index ℂ (Vec d) := Basis.mk A.independent A.spanning

theorem basis_apply (i : A.Index) : A.basis i = A.read i.val :=
  Basis.mk_apply _ _ _

def number : A.Index ≃ Fin d := A.basis.indexEquiv (Pi.basisFun ℂ (Fin d))

def frame : Vec d ≃ₗ[ℂ] Vec d := A.basis.equiv (Pi.basisFun ℂ (Fin d)) A.number

theorem frame_basis (i : A.Index) : A.frame (A.basis i) = basisVector (A.number i) := by
  simp [frame,Basis.equiv_apply,basisVector]

theorem frame_vec (i : A.Index) : A.frame (A.vec i) = basisVector (A.number i) :=
  (show A.vec i = A.basis i from (A.basis_apply i).symm) ▸ A.frame_basis i

end Alphabet
end FiniteHilbert.Monomial
