import FiniteHilbert.RegularKeyModel
import FiniteHilbert.CyclicKeyArrows

/-! Certify every cyclic-pair list and identify the key of its greatest element. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {n m r : ℕ} {x y : Classes [1,n,2]} {ks : List RegKey}
  {z w : RegKey} {u : Vec n}

open Nat.Partition

theorem descending_top (hm : 0 < m) : descending (indiscrete m) = [m] := by
  simp [descending,indiscrete_parts hm.ne']

theorem duo_top (hm : 0 < m) (hr : 0 < r) (hs : m+r = n) :
    duoNode hm hr hs (indiscrete m) (indiscrete r) = cyclicPair hm (by omega : m < n) := by
  apply (duo_rep ..).unique
  have he : atPair 0 1 (indiscrete m) (indiscrete r) = pairBlocks n m := by
    simp [atPair,atLabel,indiscrete_parts hm.ne',indiscrete_parts hr.ne',pairBlocks,
      show n-m = r by omega]
  rw [he]
  exact pair_rep _ _

theorem cyclicKeyModel (hm : 0 < m) (hl : m < n) :
    ∃ D : KeyModel (cyclicPair hm hl) (cyclicKeys n m),
      ∀ a, a.val = cyclicPair hm hl → D.code a = topKey n m := by
  have hr : 0 < n-m := by omega
  have hs : m+(n-m) = n := by omega
  obtain ⟨D,hD⟩ := descendKeys (datumNode hm hr hs) datumKey
    (fun _ ↦ mem_datumNodes hm hr hs) (datum_eq hm hr hs) (cyclicKeys_nodup n m)
    (fun _ ↦ mem_cyclicKeys hs) (fun a _ ↦ lower_datum hm hr hs a)
  refine ⟨D,fun a e ↦ ?_⟩
  rw [hD (.inr (indiscrete m,indiscrete (n-m))) a (e.trans (duo_top hm hr hs).symm)]
  rw [datumKey,duoKey,descending_top hm,descending_top hr,topKey]

end FiniteHilbert.Segre.Collision
