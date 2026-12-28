import FiniteHilbert.SymmetryRecipe

/-!
# Completeness of the printed generators

The proofs compare the bit action with the exact printed name of
every vertex. In particular F7 uses one simultaneous triple exchange.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Symmetry

variable {H K : HF}

open Calculator Fixed

theorem Describes.small {n j : ℕ} {D : SmallOrder n} (S : Swaps D j)
    (s : Recipe) (h : s.length = j)
    (test : ∀ (b : Bits j) (i : Fin n),
      applyBits s (List.ofFn b) (D.name i) = D.name (S.move b i)) :
    Describes s (fun x : D.Vertex ↦ D.name x.idx) := by
  subst j
  exact ⟨S.model,fun b x ↦ test b x.idx⟩

theorem ladder_names :
    Describes [[("U3","V2")]] (fun v : f6.Vertex ↦
      render .ladder ((grid 1 2 1).name (OrderShape.five.symm v))) := by
  refine ⟨six.model,?_⟩
  have test : ∀ (b : Bits 1) (i : Fin 5),
      applyBits [[("U3","V2")]] (List.ofFn b)
        (render .ladder ((grid 1 2 1).name (OrderShape.five.symm (f6.enum i)))) =
        render .ladder ((grid 1 2 1).name (OrderShape.five.symm (f6.enum (six.move b i)))) :=
    by decide +kernel
  exact fun b x ↦ test b x.idx

theorem triangle_names :
    Describes [[("(1,2)","(2,1)")]] (fun v : f6.Vertex ↦
      render .triangle ((grid 1 1 1).name (OrderShape.five.symm v))) := by
  refine ⟨six.model,?_⟩
  have test : ∀ (b : Bits 1) (i : Fin 5),
      applyBits [[("(1,2)","(2,1)")]] (List.ofFn b)
        (render .triangle ((grid 1 1 1).name (OrderShape.five.symm (f6.enum i)))) =
        render .triangle ((grid 1 1 1).name (OrderShape.five.symm (f6.enum (six.move b i)))) :=
    by decide +kernel
  exact fun b x ↦ test b x.idx

theorem printed (r : Row H) : Describes (generators r) (display r) := by
  cases r <;> try exact empty_recipe _ rfl rfl
  case f4one t ht =>
    match t with
    | 0 => omega
    | 1 =>
      let r := Row.f4one 1 ht
      refine ladder_names.map (OrderShape.five.symm.trans r.iso) ?_
      intro x
      exact display_iso r _
    | _+2 => exact empty_recipe _ rfl rfl
  case f4long t s ht hs =>
    match t with
    | 0 => omega
    | 1 =>
      let r := Row.f4long 1 s ht hs
      refine triangle_names.map (OrderShape.five.symm.trans r.iso) ?_
      intro x
      exact display_iso r _
    | _+2 => exact empty_recipe _ rfl rfl
  case f6 s hs =>
    let r := Row.f6 s hs
    apply (Describes.small six [[("z²","z")]] rfl (by decide +kernel)).map r.iso
    exact display_iso r
  case f7short =>
    apply (Describes.small sevenShort [[("C*","R*"),("C+","R+"),("C0","R0")]]
      rfl (by decide +kernel)).map Row.f7short.iso
    exact display_iso Row.f7short
  case f7long s hs =>
    let r := Row.f7long s hs
    apply (Describes.small sevenLong [[("C*","R*"),("C+","R+"),("C0","R0")]]
      rfl (by decide +kernel)).map r.iso
    exact display_iso r
  case f8b =>
    apply (Describes.small eight [[("D5","T4")]] rfl (by decide +kernel)).map Row.f8b.iso
    exact display_iso Row.f8b
  case f12 s hs =>
    let r := Row.f12 s hs
    apply (Describes.small twelve [[("S0","D1")],[("D0","T2")],[("T0","O2")]]
      rfl (by decide +kernel)).map r.iso
    exact display_iso r

theorem unique_bits (r : Row H) (e : Classes H ≃o Classes H) :
    ∃! b : Bits (generators r).length, ∀ x,
      applyBits (generators r) (List.ofFn b) (display r x) = display r (e x) :=
  (printed r).unique (display_injective r) e

end FiniteHilbert.Symmetry
