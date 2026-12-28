import FiniteHilbert.DeterminantLabel
import FiniteHilbert.FixedMinorRanks

/-! On the regular locus the determinant class and two minor dimensions suffice. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

def determinantName : Fin 4 → TerminalQuartic.Label :=
  ![.pure,.triple,.double,.regular (some (-27/64))]

theorem determinantName_vertex (k : Fin 4) :
    (determinantName k).vertex = quarticType k := by
  fin_cases k <;> simp [determinantName,TerminalQuartic.Label.vertex,quarticType,
    TerminalQuartic.special]

def regular (r₂ r₃ : ℕ) : TerminalQuartic.Label → Label
  | .pure => .core (if r₃ = 4 then 4 else if r₃ = 3 then 7 else if r₂ = 3 then 10 else 11)
  | .triple => .core (if r₃ = 4 then 1 else if r₃ = 3 then 5 else 9)
  | .double => .core (if r₃ = 4 then 2 else if r₃ = 3 then 6 else 8)
  | .regular t =>
    if h : t = some (-27/64) then .core (if r₃ = 4 then 0 else 3) else .moving ⟨t,h⟩

theorem regular_table (i : Fin 12) :
    regular (fixedRanks (reg i)).1 (fixedRanks (reg i)).2 (determinantName (kind i)) =
      .core (reg i) := by
  have h (u v : ℕ) : regular u v (.regular (some (-27/64))) =
      .core (if v = 4 then 0 else 3) := by simp [regular]
  fin_cases i <;> first | rfl |
    (change regular _ _ (.regular (some (-27/64))) = _
     rw [h]
     rfl)

theorem regular_moving (r₂ r₃ : ℕ) {l : TerminalQuartic.Label} {t : Parameter}
    (he : l.vertex = .regular t.val) : (regular r₂ r₃ l).vertex = .moving t := by
  cases l with
  | regular s =>
    obtain he' := TerminalQuartic.Vertex.regular.inj he
    have hn : s ≠ some (-27/64) :=
      fun h ↦ t.property (he'.symm.trans ((TerminalQuartic.Label.cast_special s).mpr h))
    rw [regular,dif_neg hn]
    exact congrArg Vertex.moving (Subtype.ext he')
  | _ => contradiction

theorem regular_correct {P : Projection 4 2} {x : Classes [1,4,2]}
    {l : TerminalQuartic.Label} (hp : law P ∈ orbit x) (hd : HasDet x l.vertex) :
    diagram (regular (width P 2) (width P 3) l).vertex = x := by
  rcases core_full x with ⟨i,rfl⟩|⟨t,rfl⟩
  · rcases cases_core i with ⟨j,rfl⟩|⟨j,rfl⟩
    · have hw := fixed_width hp
      rw [fixed_reg] at hd
      have he : l = determinantName (kind j) := TerminalQuartic.Label.injective
        ((hd.unique (hasDet_discrete j)).trans (determinantName_vertex _).symm)
      have h₂ : width P 2 = (fixedRanks (reg j)).1 := congrArg Prod.fst hw
      have h₃ : width P 3 = (fixedRanks (reg j)).2 := congrArg Prod.snd hw
      rw [he,h₂,h₃,regular_table]
      rfl
    rw [fixed_sing] at hd
    exact (hd.regular (point_in_locus j)).elim
  rw [regular_moving _ _ (hd.unique (hasDet_generic t))]
  rfl

end FiniteHilbert.Segre.Four.Probe
