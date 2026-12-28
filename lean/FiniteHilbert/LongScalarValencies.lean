import FiniteHilbert.LongScalarLevels
import FiniteHilbert.UniformValency

/-! Neighbours at the bottom, at the constant, and at the maximal families. -/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
open FiniteHilbert.Moduli FiniteHilbert.Presentation
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}

variable (hd : 2 ≤ d) (hl : d < e)

theorem only_constant {a : Classes (hilbert d e)} :
    Arrow a (origin hd hl.le) ↔ a = monoClass hd hl.le 0 := by
  constructor
  · intro h
    have hh := (unit hd hl).1 h
    rw [dim_zero hd hl] at hh
    rcases strata hd hl a with rfl|rfl|⟨j,hj,hj',rfl⟩|⟨r,u,hr,hu,rfl⟩
    · exact (no_cover_to_origin hd hl h).elim
    · rfl
    · rw [dim_mono hd hl hj hj'] at hh
      omega
    rw [dim_many hd hl hr hu] at hh
    omega
  rintro rfl
  exact (covers_constant hd hl).mpr rfl

theorem constant_sources :
    {a | Arrow a (monoClass hd hl.le 0)} =
      monoClass hd hl.le '' (↑(Finset.Icc 1 (d-2)) : Set ℕ) := by
  ext a
  constructor
  · intro h
    have hh := (unit hd hl).1 h
    rw [dim_constant hd hl] at hh
    rcases strata hd hl a with rfl|rfl|⟨j,hj,hj',rfl⟩|⟨r,u,hr,hu,rfl⟩
    · exact (no_cover_to_origin hd hl h).elim
    · exact (lt_irrefl _ h.lt).elim
    · exact ⟨_,Finset.mem_Icc.mpr ⟨hj,hj'⟩,rfl⟩
    rw [dim_many hd hl hr hu] at hh
    omega
  rintro ⟨j,hj,rfl⟩
  obtain ⟨hp,hb⟩ := Finset.mem_Icc.mp hj
  exact (covers_mono hd hl hb hp).mpr rfl

theorem valencies_zero : valencies (origin hd hl.le) = (1,0) := by
  have hs : {a | Arrow a (origin hd hl.le)} = {monoClass hd hl.le 0} :=
    Set.ext fun _ ↦ only_constant hd hl
  have ht : {a | Arrow (origin hd hl.le) a} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ↦ no_cover_to_origin hd hl
  rw [valencies,hs,ht,Set.encard_empty,Set.encard_singleton]

theorem valencies_constant :
    valencies (monoClass hd hl.le 0) = (↑(d-2),1) := by
  have ht : {a | Arrow (monoClass hd hl.le 0) a} = {origin hd hl.le} :=
    Set.ext fun _ ↦ covers_constant hd hl
  have hi : Set.InjOn (monoClass hd hl.le) ↑(Finset.Icc 1 (d-2)) :=
    fun _ h _ g ↦ (mono_inj hd hl (Finset.mem_Icc.mp h).2 (Finset.mem_Icc.mp g).2).mp
  rw [valencies,constant_sources hd hl,ht,hi.encard_image,Set.encard_coe_eq_coe_finsetCard,
    Nat.card_Icc,Nat.add_sub_cancel,Set.encard_singleton]

theorem valencies_many (hr : r ≤ d-2) (hu : ¬Constant u) :
    valencies (algebra hd hl.le u) = (0,↑(exponents u).card) := by
  have hs : {a | Arrow a (algebra hd hl.le u)} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.lt.not_ge (maximal hd hl hr hu h.le)
  have ht : {a | Arrow (algebra hd hl.le u) a} = monoClass hd hl.le '' (exponents u : Set ℕ) := by
    ext a
    rw [Set.mem_setOf,Arrow,covers hd hl hr hu,Set.mem_image]
    simp only [Finset.mem_coe,eq_comm]
  have hj {i} (hi : i ∈ exponents u) := (exponent_bounds (positive hu) hi).2.trans hr
  have hi : Set.InjOn (monoClass hd hl.le) (exponents u : Set ℕ) :=
    fun _ h _ g ↦ (mono_inj hd hl (hj h) (hj g)).mp
  rw [valencies,hs,ht,Set.encard_empty,hi.encard_image,Set.encard_coe_eq_coe_finsetCard]

end FiniteHilbert.LongScalar
