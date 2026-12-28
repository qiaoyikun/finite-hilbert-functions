import FiniteHilbert.SimpleKeyModel
import FiniteHilbert.RegularKeyLengths
import FiniteHilbert.RegularKeyPaths

/-! Exactness of both diagram commands and agreement with the count commands. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {n m r : ℕ} {x y : Classes [1,n,2]} {ks : List RegKey}
  {z w : RegKey} {u : Vec n}
open Four

def DiagramCorrect (x : Classes [1,n,2]) (ks : List RegKey) (counts : ℕ × ℕ) :=
  ks.Nodup ∧ (keyArrows n ks).Nodup ∧ keySizes n ks = counts ∧
  ∃ f : regularBelow x → RegKey, Function.Injective f ∧
    (∀ z, z ∈ ks ↔ ∃ a, z = f a) ∧
    (∀ z w, (z,w) ∈ keyArrows n ks ↔
      ∃ a b : regularBelow x, b.val ⋖ a.val ∧ z = f a ∧ w = f b) ∧
    (∀ a b, keyPath n ks (f a) (f b) ↔ b.val ≤ a.val)

theorem KeyModel.correct (D : KeyModel x ks) {c : ℕ × ℕ}
    (hc : c = ((regularBelow x).ncard,inside (regularBelow x))) :
    DiagramCorrect x ks c :=
  ⟨D.distinct,keyArrows_nodup n D.distinct,D.lengths.trans hc.symm,
    D.code,D.inj,D.keys,fun _ _ ↦ D.steps,D.path⟩

theorem cyclicDiagram_correct (hm : 0 < m) (hl : m < n) :
    DiagramCorrect (cyclicPair hm hl) (cyclicKeys n m) (pairStats n m) :=
  (cyclicKeyModel hm hl).choose.correct (pairStats_spec hm hl)

theorem simpleDiagram_correct (hn : 2 ≤ n) (hu : Function.Injective u)
    (hx : Represents (singles u) x) :
    DiagramCorrect x (simpleKeys n) (simpleStats n) := by
  obtain ⟨D⟩ := simpleKeyModel hn hu hx
  exact D.correct (simpleStats_spec hn hu hx)

end FiniteHilbert.Segre.Collision
