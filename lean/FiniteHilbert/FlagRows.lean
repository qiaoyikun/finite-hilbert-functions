import FiniteHilbert.FlagLengths
import FiniteHilbert.FlagBinary
import FiniteHilbert.FlagTernary
import FiniteHilbert.ChainProfile
import FiniteHilbert.Heights

/-!
# The total number of maximal chains in each Hilbert stratum

Transport the result to the isomorphism classes along the full order
isomorphism, including the exceptional order with two maximal elements.
-/

open HilbertModality
namespace FiniteHilbert.Row

open Flags

variable {H : HF}

theorem chain_total (r : Row H) :
    Nat.card (Flag (Classes H)) = (r.chainProfile.map Prod.snd).sum := by
  rw [← Nat.card_congr (Flag.map r.iso)]
  cases r <;> simp only [chainProfile,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.add_zero]
  case field | f1 => exact Nat.card_unique (α := Flag (Fin 1))
  case f2 n _ _ _ | f3 n _ => exact Nat.card_unique (α := Flag (Fin n))
  case f4zero t _ => exact Nat.card_unique (α := Flag (Fin (t+1)))
  case f4one t _ => exact ladder_count t
  case f4long t _ _ _ =>
    rw [fastCatalan_eq]
    exact triangle_count t
  case f5 => exact Nat.card_unique (α := Flag (Fin 3))
  case f6 => exact f6_count
  case f7short => exact f7short_count
  case f7long => exact f7long_count
  case f8a => exact f8_1_count
  case f8b => exact f8_2_count
  case f8c => exact f8_3_count
  case f9zero | f11a => exact pencils_count
  case f9tail => exact f9tail_count
  case f10 m _ => exact ternary_count m
  case f11b => exact Nat.card_unique (α := Flag (Fin 7))
  case f12 => exact f12_count


theorem chain_single (r : Row H) {d c : ℕ} (he : r.chainProfile = [(d,c)]) :
    multiplicity (Classes H) d = c := by
  haveI := r.finite
  haveI : Nonempty (Classes H) := ⟨r.bottom.exists.choose⟩
  have h : ∀ m, HasLength (Classes H) m → m = d := by
    intro m
    rw [r.hasLength_iff,← r.chain_support,he]
    simp
  rw [Flags.pure h,r.chain_total,he]
  simp

private theorem pair_count {P : Type*} [PartialOrder P] {d c l a m b : ℕ}
    (h : (d,c) ∈ [(l,a),(m,b)]) (hv : multiplicity P l = a ∧ multiplicity P m = b) :
    multiplicity P d = c := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hv.1
  exact hv.2

theorem chain_entry (r : Row H) {d c : ℕ} (h : (d,c) ∈ r.chainProfile) :
    multiplicity (Classes H) d = c := by
  by_cases hs : r.chainProfile = [(d,c)]
  · exact r.chain_single hs
  rw [← multiplicity_eq r.iso]
  cases r <;> simp only [chainProfile] at h hs
  all_goals try exact (hs (congrArg (fun v ↦ [v]) (List.mem_singleton.mp h).symm)).elim
  all_goals first | exact pair_count h pencils_lengths | exact pair_count h f9tail_lengths


theorem chain_iff (r : Row H) (d c : ℕ) :
    (d,c) ∈ r.chainProfile ↔ multiplicity (Classes H) d = c ∧ 0 < c := by
  haveI := r.finite
  have h : 0 < multiplicity (Classes H) d ↔ d ∈ r.chainProfile.map Prod.fst := by
    rw [multiplicity_pos,r.hasLength_iff,r.chain_support]
  constructor
  · intro hc
    exact ⟨r.chain_entry hc,(r.chain_entry hc) ▸ h.mpr (List.mem_map.mpr ⟨_,hc,rfl⟩)⟩
  rintro ⟨rfl,hc⟩
  obtain ⟨⟨m,v⟩,hm,rfl⟩ := List.mem_map.mp (h.mp hc)
  exact (r.chain_entry hm).symm ▸ hm

end FiniteHilbert.Row

namespace FiniteHilbert.Calculator

theorem chainProfile?_isSome (H : HF) :
    (chainProfile? H).isSome ↔ Nonempty (Classes H) ∧ Finite (Classes H) := by
  rw [chainProfile?,Option.isSome_map,row?_isSome,finite_list]

theorem chainProfile?_correct {H : HF} {p : List (ℕ × ℕ)} (h : chainProfile? H = some p) :
    (p.map Prod.fst).Pairwise (· < ·) ∧
    Nat.card (Flag (Classes H)) = (p.map Prod.snd).sum ∧
    ∀ d c, (d,c) ∈ p ↔ Nat.card (Flags.Sized (Classes H) (d+1)) = c ∧ 0 < c := by
  obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨?_,r.chain_total,r.chain_iff⟩
  rw [r.chain_support]
  cases r <;> simp [Row.heights]

end FiniteHilbert.Calculator
