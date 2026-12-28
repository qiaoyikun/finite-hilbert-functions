import FiniteHilbert.FlagSums
import Mathlib.Data.SetLike.Fintype

/-!
# The number of maximal chains, with and without a length constraint
-/

noncomputable section
namespace FiniteHilbert.Flags

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- A flag with m vertices. -/
abbrev Sized (P : Type*) [PartialOrder P] (m : ℕ) :=
  {s : Flag P // (s : Set P).ncard = m}

/-- The chains of length d have d+1 vertices. -/
def multiplicity (P : Type*) [PartialOrder P] (d : ℕ) : ℕ := Nat.card (Sized P (d+1))

/-- Adjoining x gives a saturated path from x down to a minimal element. -/
def ways (x : P) := Nat.card (Flag (Set.Iio x))

def waysAt (d : ℕ) (x : P) := Nat.card (Sized (Set.Iio x) d)

def sizeEquiv (e : P ≃o Q) (m : ℕ) : Sized P m ≃ Sized Q m :=
  Equiv.subtypeEquiv (Flag.map e) fun s ↦ by
    rw [Flag.coe_map,Set.ncard_image_of_injective _ e.injective]

theorem multiplicity_eq (e : P ≃o Q) (d : ℕ) : multiplicity P d = multiplicity Q d :=
  Nat.card_congr (sizeEquiv e _)

variable [Finite P]

def pieces (P : Type*) [PartialOrder P] [Finite P] [Nonempty P] (d : ℕ) :
    (Σ x : {x : P // IsMax x}, Sized (Set.Iio x.val) d) ≃ Sized P (d+1) := by
  let e : (Σ x : {x : P // IsMax x}, Sized (Set.Iio x.val) d) ≃
      {p : (Σ x : {x : P // IsMax x}, Flag (Set.Iio x.val)) //
        (p.2 : Set (Set.Iio p.1.val)).ncard = d} :=
    ⟨fun p ↦ ⟨⟨p.1,p.2.val⟩,p.2.property⟩,fun p ↦ ⟨p.val.1,p.val.2,p.property⟩,
      fun _ ↦ rfl,fun _ ↦ rfl⟩
  apply e.trans
  refine Equiv.subtypeEquiv (decompose P) ?_
  rintro ⟨x,t⟩
  change (t : Set (Set.Iio x.val)).ncard = d ↔
    (attach x.property t : Set P).ncard = d+1
  rw [attach_size _ _ (Set.toFinite _),Nat.succ.injEq]

theorem flag_count (P : Type*) [PartialOrder P] [Finite P] [Nonempty P] :
    Nat.card (Flag P) = total {x : P | IsMax x} ways := by
  letI := Fintype.ofFinite {x : P // IsMax x}
  letI : Fintype ↥{x : P | IsMax x} := (inferInstanceAs (Fintype {x : P // IsMax x}))
  rw [← Nat.card_congr (decompose P),Nat.card_sigma,total_subtype]
  rfl

theorem multiplicity_sum (P : Type*) [PartialOrder P] [Finite P] [Nonempty P] (d : ℕ) :
    multiplicity P d = total {x : P | IsMax x} (waysAt d) := by
  letI := Fintype.ofFinite {x : P // IsMax x}
  letI : Fintype ↥{x : P | IsMax x} := (inferInstanceAs (Fintype {x : P // IsMax x}))
  rw [multiplicity,← Nat.card_congr (pieces P d),Nat.card_sigma,total_subtype]
  rfl

theorem top_count (x : P) (h : IsTop x) : Nat.card (Flag P) = ways x := by
  haveI : Nonempty P := ⟨x⟩
  have he : {y : P | IsMax y} = {x} := by
    ext y
    exact ⟨fun hy ↦ IsMax.eq_of_le hy (h _),fun he ↦ (show y = x from he) ▸ h.isMax⟩
  rw [flag_count,he,total_one]

end FiniteHilbert.Flags
