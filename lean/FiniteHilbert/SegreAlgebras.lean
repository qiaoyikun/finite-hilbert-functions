import FiniteHilbert.SegreRealize
import FiniteHilbert.SegreOutputs

/-! Realizing a prescribed list by two symmetric products on standard coordinates. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre

open scoped Classical

variable {n q : ℕ} {A B : Projection n 2} {x y : Classes [1,n,2]} {L M : Blocks ℂ}

def pair (B : Vec n →ₗ[ℂ] Dual ℂ (Vec n)) (T : End ℂ (Vec n)) : Product n (Vec 2) :=
  LinearMap.mk₂ ℂ (fun x y ↦ ![B x y,B (T x) y])
    (by intros; funext i; fin_cases i <;> simp)
    (by intros; funext i; fin_cases i <;> simp)
    (by intros; funext i; fin_cases i <;> simp)
    (by intros; funext i; fin_cases i <;> simp)

theorem pencil_of_admits {T : End ℂ (Vec n)} (h : Admits T) :
    ∃ (A : Projection n 2) (k : Regular (tensor A) first), op k = T := by
  obtain ⟨B,hi,hs,ht⟩ := h
  have hp (x y) : pair B T x y = pair B T y x := by
    change ![B x y,B (T x) y] = ![B y x,B (T y) x]
    rw [hs x y,ht x y,hs x (T y)]
  let A := lift (pair B T) hp
  have ha (x y) : tensor A x y = ![B x y,B (T x) y] := lift_mul (pair B T) hp x y
  have hk : Regular (tensor A) first := by
    have he : member (tensor A) first = B := by
      refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
      rw [member_apply,ha]
      rfl
    rw [Regular,he]
    exact ⟨hi,(injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hi⟩
  refine ⟨A,hk,LinearMap.ext fun x ↦ hk.ext fun y ↦ ?_⟩
  rw [op,ratio_spec,ha,ha]
  rfl

theorem exists_pencil (h : Admissible L) (hd : size L = n) :
    ∃ (A : Projection n 2) (k : Regular (tensor A) first),
      Function.Surjective A ∧ Records (op k) L := by
  subst n
  obtain ⟨T,hr,hb⟩ := realize h.1
  obtain ⟨A,k,he⟩ := pencil_of_admits hb
  have hr' : Records (op k) L := he.symm ▸ hr
  exact ⟨A,k,(onto_iff k).mpr (hr'.nonscalar.mp h),hr'⟩

def Represents (L : Blocks ℂ) (x : Classes [1,n,2]) : Prop :=
  ∃ (A : Projection n 2) (k : Regular (tensor A) first), law A ∈ orbit x ∧ Records (op k) L

theorem admissible_iff (hd : size L = n) :
    Admissible L ↔ ∃ x : Classes [1,n,2], Represents L x := by
  constructor
  · intro h
    obtain ⟨A,k,ha,hr⟩ := exists_pencil h hd
    have hn : 0 < n := hd ▸ (Nat.zero_le _).trans_lt (h.2 0)
    let z : Locus [1,n,2] := ⟨law A,mem hn (by decide) ha⟩
    exact ⟨ofLaw z,A,k,law_in_orbit z,hr⟩
  rintro ⟨x,A,k,ha,hr⟩
  exact hr.nonscalar.mpr ((onto_iff k).mp (surj_of_orbit ha))

theorem Represents.eq_iff (h : Represents L x) (k : Represents M y) :
    x = y ↔ Match L M := by
  obtain ⟨A,u,ha,hL⟩ := h
  obtain ⟨B,v,hb,hM⟩ := k
  exact class_iff ha hb u v hL hM

theorem Represents.unique (h : Represents L x) (k : Represents L y) : x = y :=
  (h.eq_iff k).mpr (Match.refl L)

end FiniteHilbert.Segre
