import FiniteHilbert.LongScalarMultiplicity

/-! Data for the effective order and valency tests. -/
open HilbertModality hiding X
open FiniteHilbert.Dense
namespace FiniteHilbert.LongScalar

variable {K : Type*} [Field K] [DecidableEq K] {φ : K →+* ℂ}
variable {n r l d e i j : ℕ} {a b : ℕ → K}


/-- A many-root tag records the finite set of outgoing exponents.
Two such tags can describe different points. -/
inductive Tag
  | zero
  | power (j : ℕ)
  | many (J : Finset ℕ)
  deriving DecidableEq

structure Profile where
  zero : Bool
  degree : ℕ
  layers : List ℕ

def profile (n : ℕ) (a : ℕ → K) : Profile :=
  let r := last n a
  ⟨decide (a r = 0),r,degrees n (n+2) a⟩

def Profile.distinct (P : Profile) : ℕ := gap P.layers 0

def Profile.indices (P : Profile) : Finset ℕ :=
  insert P.degree ((Finset.Icc 1 P.degree).filter fun j ↦ 0 < Dense.blocks P.layers j)

def Profile.tag (P : Profile) : Tag :=
  if P.zero then .zero else if P.distinct ≤ 1 then .power P.degree else .many P.indices

open Polynomial BinaryForms

noncomputable section

variable {p : ℂ[X]} {u : Vec r}

theorem degree_read (h : Reads φ n a p) :
    (profile n a).degree = p.natDegree := h.last_eq

theorem zero_read (h : Reads φ n a p) :
    (profile n a).zero = true ↔ p = 0 := by simp [profile,h.zero_iff]

theorem indices_read (h : Reads φ n a p) (hp : p ≠ 0)
    (he : p = C p.leadingCoeff * split u) (hr : r = p.natDegree) :
    (profile n a).indices = exponents u := by
  ext j
  simp only [Profile.indices,degree_read h,← hr,Finset.mem_insert,Finset.mem_filter,
    Finset.mem_Icc,mem_exponents]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨⟨hj,hl⟩,h'⟩
    exact (size_read h hp he hj (hl.trans (hr.trans_le h.bound))).mp h'
  rintro ⟨i,rfl⟩
  have hj := mult_pos u i
  have hm := mult_le u i
  exact ⟨⟨hj,hm⟩,(size_read h hp he hj (hm.trans (hr.trans_le h.bound))).mpr ⟨i,rfl⟩⟩

end

end FiniteHilbert.LongScalar
