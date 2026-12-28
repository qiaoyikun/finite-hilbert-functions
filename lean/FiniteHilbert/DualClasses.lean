import FiniteHilbert.QuadraticPairing
import FiniteHilbert.Components

/-!
# Complementary quadratic Hilbert functions

Duality is first a relation on the actual unmarked classes. Uniqueness
uses the inverse transpose on the generators and allows any choice of
basis in the output space.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.SymSq

variable {n q r : ℕ} {a : Classes [1,n,q]} {b c : Classes [1,n,r]}

def DualPair (a : Classes [1,n,q]) (b : Classes [1,n,r]) : Prop :=
  ∃ (A : Projection n q) (B : Projection n r),
    law A ∈ orbit a ∧ law B ∈ orbit b ∧ LinearMap.ker B = perp (LinearMap.ker A)

theorem DualPair.symm (h : DualPair a b) : DualPair b a := by
  obtain ⟨A,B,ha,hb,hk⟩ := h
  exact ⟨B,A,hb,ha,by rw [hk,perp_perp]⟩

theorem surj_of_orbit {A : Projection n q} (ha : law A ∈ orbit a) : Function.Surjective A :=
  surj_of_mem (orbit_subset a ha)

theorem DualPair.unique (h : DualPair a b) (h' : DualPair a c) : b = c := by
  obtain ⟨A,B,ha,hb,hk⟩ := h
  obtain ⟨C,D,hc,hd,hl⟩ := h'
  obtain ⟨g,hg⟩ := ker_of_orbit (surj_of_orbit ha) (lawOrbit_trans (lawOrbit_symm ha) hc)
  have ho : law B ∈ lawOrbit (law D) := by
    apply orbit_of_ker (surj_of_orbit hd) (surj_of_orbit hb) (transpose g)
    intro w
    rw [← LinearMap.mem_ker,← LinearMap.mem_ker,hk,hl]
    exact perp_act_iff g hg w
  have he := (ofLaw_eq_iff (rep c) (rep b)).mpr
    (lawOrbit_trans (lawOrbit_trans hd ho) (lawOrbit_symm hb))
  simpa only [ofLaw_rep] using he.symm

theorem projection_in_orbit (a : Classes [1,n,q]) :
    ∃ A : Projection n q, law A ∈ orbit a := by
  obtain ⟨A,_,ha⟩ := exists_projection (n := n) (q := q) (rep a).property
  exact ⟨A,lawOrbit_symm ha⟩

theorem dual_exists (hn : 0 < n) (hr : 0 < r) (hs : q + r = monomialCount n 2)
    (a : Classes [1,n,q]) : ∃ b : Classes [1,n,r], DualPair a b := by
  obtain ⟨A,ha⟩ := projection_in_orbit a
  obtain ⟨B,hb,hk⟩ := perp_projection (surj_of_orbit ha) hs
  let z : Locus [1,n,r] := ⟨law B,mem hn hr hb⟩
  exact ⟨ofLaw z,A,B,ha,law_in_orbit z,hk⟩

def dualClass (hn : 0 < n) (hr : 0 < r) (hs : q + r = monomialCount n 2)
    (a : Classes [1,n,q]) : Classes [1,n,r] := (dual_exists hn hr hs a).choose

theorem dual_spec (hn : 0 < n) (hr : 0 < r) (hs : q + r = monomialCount n 2)
    (a : Classes [1,n,q]) : DualPair a (dualClass hn hr hs a) :=
  (dual_exists hn hr hs a).choose_spec

theorem dual_eq_iff (hn : 0 < n) (hr : 0 < r) (hs : q + r = monomialCount n 2) :
    dualClass hn hr hs a = b ↔ DualPair a b :=
  ⟨fun h ↦ h ▸ dual_spec hn hr hs a,(dual_spec hn hr hs a).unique⟩

theorem dual_dual (hn : 0 < n) (hq : 0 < q) (hr : 0 < r)
    (hs : q + r = monomialCount n 2) (hs' : r + q = monomialCount n 2) (a : Classes [1,n,q]) :
    dualClass hn hq hs' (dualClass hn hr hs a) = a :=
  (dual_eq_iff _ _ _).mpr (dual_spec hn hr hs a).symm

def dualEquiv (hn : 0 < n) (hq : 0 < q) (hr : 0 < r) (hs : q + r = monomialCount n 2) :
    Classes [1,n,q] ≃ Classes [1,n,r] :=
  let hs' := (Nat.add_comm r q).trans hs
  ⟨dualClass hn hr hs,dualClass hn hq hs',dual_dual hn hq hr hs hs',dual_dual hn hr hq hs' hs⟩

end FiniteHilbert.SymSq
