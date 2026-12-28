import FiniteHilbert.AdjoinGenerators
import FiniteHilbert.OrderCounts

/-! The image consists exactly of systems of bounded active dimension. -/
noncomputable section
open HilbertModality HilbertModality.Quad Module
namespace FiniteHilbert.SymSq

variable {n q m p r s : ℕ} {A : Projection n q} {B : Projection m p} {C : Projection r s}
variable {a b : Classes [1,n,q]}

theorem split_map {V : Type} [AddCommGroup V] [Module ℂ V] (T : Vec m →ₗ[ℂ] V)
    (hr : finrank ℂ (LinearMap.range T) ≤ n) :
    ∃ (f : Vec m →ₗ[ℂ] Vec n) (u : Vec n →ₗ[ℂ] Vec m), ∀ x, T (u (f x)) = T x := by
  obtain ⟨p,i,hi⟩ := split_over (show finrank ℂ (LinearMap.range T) ≤ finrank ℂ (Vec n)
    by rw [show finrank ℂ (Vec n) = n by simp [Vec]]; exact hr)
  obtain ⟨s,hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  refine ⟨i.comp T.rangeRestrict,s.comp p,fun x ↦ ?_⟩
  change T (s (p (i (T.rangeRestrict x)))) = T x
  rw [hi]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (T.rangeRestrict x))

theorem reduce_inputs (A : Projection m q)
    (hr : finrank ℂ (LinearMap.range (tensor A)) ≤ n) :
    ∃ (f : Vec m →ₗ[ℂ] Vec n) (u : Vec n →ₗ[ℂ] Vec m),
      pull (pull A u LinearMap.id) f LinearMap.id = A := by
  obtain ⟨f,u,ht⟩ := split_map (tensor A) hr
  refine ⟨f,u,?_⟩
  apply hom_ext
  intro x y
  change tensor (pull (pull A u LinearMap.id) f LinearMap.id) x y = tensor A x y
  rw [tensor_pull,tensor_pull,LinearMap.id_apply,LinearMap.id_apply,ht,tensor_symm A x,ht,
    tensor_symm]

variable (hn : 0 < n) (hq : 0 < q) (hm : n ≤ m)

theorem Adds.eq {c : Classes [1,m,q]} (h : Adds a c) : adjoin hn hq hm a = c :=
  le_antisymm (((adjoin_spec hn hq hm a).1.compare h).mpr le_rfl)
    ((h.compare (adjoin_spec hn hq hm a).1).mpr le_rfl)

theorem adjoin_range (c : Classes [1,m,q]) :
    c ∈ Set.range (adjoin hn hq hm) ↔ activeDim c ≤ n := by
  constructor
  · rintro ⟨a,rfl⟩
    rw [(adjoin_spec hn hq hm a).2]
    exact active_le _
  intro hc
  obtain ⟨P,hP⟩ := projection_in_orbit c
  rw [active_rank hP] at hc
  obtain ⟨f,u,hu⟩ := reduce_inputs P hc
  let A := pull P u LinearMap.id
  have ha : Function.Surjective A := surj_of_pull (f := f) (by rw [hu]; exact surj_of_orbit hP)
  let z : Locus [1,n,q] := ⟨law A,mem hn hq ha⟩
  have h : Mutual A P := ⟨by simpa only [show pull A f LinearMap.id = P from hu] using Restricts.of_pull A f LinearMap.id,
    Restricts.of_pull P u LinearMap.id⟩
  exact ⟨ofLaw z,Adds.eq hn hq hm ⟨A,P,law_in_orbit z,hP,h⟩⟩

theorem adjoin_lower : IsLowerSet (Set.range (adjoin hn hq hm)) := by
  intro a b h ha
  exact (adjoin_range hn hq hm b).mpr ((active_mono h).trans ((adjoin_range hn hq hm a).mp ha))

theorem adjoin_arrow (a b : Classes [1,n,q]) :
    Arrow (adjoin hn hq hm a) (adjoin hn hq hm b) ↔ Arrow a b := by
  let f := adjoin hn hq hm
  constructor
  · rintro ⟨h,he⟩
    exact ⟨f.lt_iff_lt.mp h,fun _ hu hv ↦ he (f.lt_iff_lt.mpr hu) (f.lt_iff_lt.mpr hv)⟩
  rintro ⟨h,he⟩
  refine ⟨f.lt_iff_lt.mpr h,?_⟩
  intro c hu hv
  obtain ⟨d,rfl⟩ := adjoin_lower hn hq hm hv.le (Set.mem_range_self a)
  exact he (f.lt_iff_lt.mp hu) (f.lt_iff_lt.mp hv)

end FiniteHilbert.SymSq
