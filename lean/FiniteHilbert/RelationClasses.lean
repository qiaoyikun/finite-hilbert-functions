import FiniteHilbert.RelationDual
import FiniteHilbert.QuarticInput

/-!
# Classification by the single quartic relation on a generating pair
-/

noncomputable section
open HilbertModality HilbertModality.Binary FiniteHilbert.Terminal
open FiniteHilbert.Presentation
namespace FiniteHilbert.TerminalQuartic.Relation

/-- Explicit generators and one nonzero homogeneous equation.
The Hilbert function will impose all relations of degree five. -/
def Holds (A : LocalModel) (q : Q) : Prop :=
  q ≠ 0 ∧ ∃ x y : A.carrier, Gen A x y ∧ value q x y = 0

variable {a : Classes H} {b : Classes K} {q : Q}

theorem holds_iff :
    Holds b.out.val q ↔ q ≠ 0 ∧
      ∃ p : Space K, classOf p = b ∧ relation q ∈ plane p := by
  constructor
  · rintro ⟨hn,x,y,hg,h⟩
    obtain ⟨p,π,hk,he,hx,hy⟩ := binary_projection (a := b) hg
    refine ⟨hn,p,he,?_⟩
    rw [plane_mem,hk,RingHom.mem_ker,map_relation,hx,hy,h]
  rintro ⟨hn,p,he,hp⟩
  obtain ⟨π,_,hm,hk⟩ := projection_of_point he
  exact ⟨hn,_,_,binary_generators (a := b) hm,
    (map_relation π q).symm.trans ((hk _).mpr hp)⟩

theorem quotient_iff :
    Holds b.out.val q ↔ q ≠ 0 ∧
      ∃ p : Space K, classOf p = b ∧ p.J = Ideal.span {(relation q).val} := by
  rw [holds_iff]
  refine and_congr_right fun hn ↦ exists_congr fun p ↦ and_congr_right fun _ ↦ ?_
  refine ⟨principal hn,fun he ↦ ?_⟩
  rw [plane_mem,he]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem class_iff (ha : Has a.out.val q) :
    Holds b.out.val q ↔ b = pair.dual a := by
  rw [holds_iff]
  obtain ⟨p,hp,hq⟩ := opposite_line ha
  refine ⟨?_,fun he ↦ ⟨ha.ne_zero a.out.property,p,hp.trans he.symm,hq⟩⟩
  rintro ⟨hn,p',hp',hq'⟩
  have he := pair.right.plane_injective ((line hn hq').trans (line hn hq).symm)
  exact hp'.symm.trans ((congrArg classOf he).trans hp)

theorem dual_iff : Holds (pair.dual a).out.val q ↔ Has a.out.val q := by
  refine ⟨fun h ↦ ?_,fun h ↦ (class_iff h).mpr rfl⟩
  obtain ⟨x,hx,_⟩ := exists_unique h.1
  have he : a = x := pair.dualEquiv.injective ((class_iff hx).mp h)
  rwa [he]

theorem unique (hn : q ≠ 0) : ∃! b : Classes K, Holds b.out.val q := by
  obtain ⟨x,hx,_⟩ := exists_unique hn
  exact ⟨_,(class_iff hx).mpr rfl,fun _ h ↦ (class_iff hx).mp h⟩


theorem vertex_iff (v : Vertex) : Holds b.out.val v.form ↔ b = diagram v :=
  class_iff (diagram_has v)

theorem classify_iff {x : Input} {l : Label} :
    x.classify = some l ↔ Holds (diagram l.vertex).out.val x.cast :=
  Input.classify_iff.trans dual_iff.symm

theorem classify_class {x : Input} {l : Label} (h : x.classify = some l) :
    Holds b.out.val x.cast ↔ b = diagram l.vertex :=
  class_iff (Input.classify_iff.mp h)

theorem same_class_iff {x y : Input} (hn : x.cast ≠ 0) :
    x.classify = y.classify ↔
      ∃ b : Classes K, Holds b.out.val x.cast ∧ Holds b.out.val y.cast := by
  rw [Input.same_class_iff hn]
  constructor
  · rintro ⟨a,hx,hy⟩
    exact ⟨_,dual_iff.mpr hx,dual_iff.mpr hy⟩
  rintro ⟨b,hx,hy⟩
  obtain ⟨a,rfl⟩ := pair.dualEquiv.surjective b
  exact ⟨a,dual_iff.mp hx,dual_iff.mp hy⟩

end FiniteHilbert.TerminalQuartic.Relation
