import FiniteHilbert.Tables
import FiniteHilbert.ClosedProfile
import FiniteHilbert.Summary
import FiniteHilbert.SharpCount
import FiniteHilbert.ByLength
import FiniteHilbert.PeakAnswer
import FiniteHilbert.CompareOrders
import FiniteHilbert.OrderAmbiguity
import FiniteHilbert.RecognitionQuery
import FiniteHilbert.SymmetryReport
import FiniteHilbert.SymmetryCalculator
import FiniteHilbert.QuarticPanel
import FiniteHilbert.PlaneTestRows
import FiniteHilbert.PencilTestRows
import FiniteHilbert.QuaternaryTestRows
import FiniteHilbert.QuaternaryComparison
import FiniteHilbert.CubicPencilOutputs
import FiniteHilbert.BinaryFormTables
import FiniteHilbert.LongScalarRootInput
import FiniteHilbert.LongScalarTotals
import FiniteHilbert.LongScalarNeighbours
import FiniteHilbert.FiveCalculator
import FiniteHilbert.MomentReport
import FiniteHilbert.AutomaticModel
import FiniteHilbert.MarkIndex
import FiniteHilbert.BinaryExactQuery
import FiniteHilbert.ScalarExactQuery
import FiniteHilbert.TerminalReport
import FiniteHilbert.WrittenRegularDiagram
import FiniteHilbert.PencilRankRequest
import FiniteHilbert.WrittenRankDiagram
import Lean.Data.Json

/-! Print a Hasse diagram or read newline-delimited lists of coefficients. -/
open FiniteHilbert.Calculator Lean

private def asJson (H : List Nat) : Answer → Json
  | .empty => Json.mkObj [("kind",toJson "empty")]
  | .continuum => Json.mkObj [("kind",toJson "continuum")]
  | .finite r => Json.mkObj <| [
      ("kind",toJson "finite"),("row",toJson r.row),
      ("classes",toJson r.counts.1),("covers",toJson r.counts.2),
      ("components",toJson r.components),("adjacency",toJson r.adjacency)] ++
      match chains? H with
      | none => []
      | some c => [("chainLengths",toJson c.lengths),("ranked",toJson c.ranked)]

private def closedJson (h : List Nat) : Json :=
  Json.mkObj [("closed",toJson (closedCount h)), ("standardWords",toJson (closedList h))]

private def dimensionJson (p : StandardWords × Dimensions) : Json :=
  Json.mkObj [("standardWords",toJson p.1), ("presentation",toJson p.2.presentation),
    ("law",toJson p.2.law), ("derivations",toJson p.2.derivations)]

private def wordText (w : List Nat) : String :=
  if w.isEmpty then "1" else String.intercalate "*" (w.map fun i ↦ s!"x{i}")

private def closedText (h : List Nat) : String :=
  let ds := closedList h
  let heading := s!"Closed orbits: {ds.length}. Standard monomials in zero-based variables"
  let lines := ds.zipIdx.map fun (d,i) ↦
    s!"{i+1}. " ++ String.intercalate ", " (d.map wordText)
  String.intercalate "\n" (heading :: lines)

private def dimensionsText (h : List Nat) : String :=
  let ds := closedDimensions h
  let heading := s!"Closed orbits: {ds.length}"
  let lines := ds.zipIdx.map fun ((d,p),i) ↦
    s!"{i+1}. " ++ String.intercalate ", " (d.map wordText) ++
      s!"\n   Presentation {p.presentation}   law {p.law}   derivations {p.derivations}"
  String.intercalate "\n" (heading :: lines)

private def productLines (t : FiniteHilbert.SparseTable) : List String :=
  if t.rank == 0 then ["  The radical is zero."]
  else if t.entries.isEmpty then ["  All radical products vanish."]
  else
    let groups := t.entries.splitBy (fun u v ↦ u.1 == v.1 && u.2.1 == v.2.1)
    groups.filterMap fun group ↦ do
      let (i,j,_,_) ← group.head?
      let terms := group.mapIdx fun idx (_,_,k,c) ↦
        let sign := if idx == 0 then (if c < 0 then "-" else "")
                    else if c < 0 then " - " else " + "
        let coeff := if c.natAbs == 1 then "" else s!"{c.natAbs}*"
        sign ++ coeff ++ s!"e{k.val}"
      return s!"  e{i.val}*e{j.val} = " ++ String.join terms

private def tableText (h : List Nat) (closed : Bool) : String := Id.run do
  let d := h.tail.sum
  let heading := if d == 0 then "Radical dimension 0"
    else s!"Radical basis e0 through e{d-1}. Products commute. Unlisted products vanish."
  if closed then
    let ts := closedTables h
    if ts.isEmpty then return "No closed classes."
    let lines := ts.zipIdx.flatMap fun ((words,t),i) ↦
      let names := words.tail.mapIdx fun j w ↦ s!"e{j}={wordText w}"
      let suffix := if names.isEmpty then "" else "    " ++ String.intercalate ", " names
      (s!"Closed class {i+1}" ++ suffix) :: productLines t
    return String.intercalate "\n" (heading :: lines)
  let some ts := tables? h | return (solve h).describe
  return String.intercalate "\n" (heading :: ts.flatMap fun (label,t) ↦ label :: productLines t)

private def tableJson (t : FiniteHilbert.SparseTable) (label : String × Json) : Json :=
  let rows := t.entries.map fun (i,j,k,c) ↦ [(i.val : Int),j.val,k.val,c]
  Json.mkObj [label,("rank",toJson t.rank),("entries",toJson rows)]

private def tablesJson (h : List Nat) : Json :=
  match tables? h with
  | none => asJson h (solve h)
  | some ts => Json.mkObj [("kind",toJson "finite"),("vertices",toJson
      (ts.map fun (label,t) ↦ tableJson t ("label",toJson label)))]

private def closedTablesJson (h : List Nat) : Json :=
  toJson ((closedTables h).map fun (words,t) ↦ tableJson t ("standardWords",toJson words))

private def profileText (h : List Nat) : String :=
  let rows := (closedProfile h).map fun (p,k) ↦
    let d := dimensionData h p
    s!"{p}\t{d.law}\t{d.derivations}\t{k}"
  String.intercalate "\n" ("Presentation\tLaw\tDerivations\tClasses" :: rows)

private def chainJson (h : List Nat) : Json :=
  match chainProfile? h with
  | none => asJson h (solve h)
  | some p => Json.mkObj [("kind",toJson "finite"),("profile",toJson p),
      ("chains",toJson (p.map Prod.snd).sum)]

private def chainText (h : List Nat) : String :=
  match chainProfile? h with
  | none => (solve h).describe
  | some p =>
    let rows := p.map fun (d,n) ↦ s!"{d}\t{n}"
    String.intercalate "\n" (["Length\tMaximal chains"] ++ rows ++
      [s!"Total\t{(p.map Prod.snd).sum}"])

private def orbitJson (v : String × Dimensions) : Json :=
  Json.mkObj [("label",toJson v.1),("presentation",toJson v.2.presentation),
    ("law",toJson v.2.law),("derivations",toJson v.2.derivations)]

private def summaryJson (h : List Nat) : Json :=
  match summary? h with
  | none => asJson h (solve h)
  | some s => Json.mkObj [
      ("kind",toJson "finite"),("row",toJson s.row),
      ("classes",toJson s.classes),("covers",toJson s.covers),
      ("components",toJson s.components),("largeDrops",toJson s.largeDrops),
      ("chainLengths",toJson s.lengths),("ranked",toJson s.ranked),
      ("largest",orbitJson s.largest),("closed",orbitJson s.closed)]

private def summaryText (h : List Nat) : String :=
  match summary? h with
  | none => (solve h).describe
  | some s =>
    let format := fun (v : String × Dimensions) ↦
      s!"{v.1}\t{v.2.presentation}\t{v.2.law}\t{v.2.derivations}"
    let drops := if s.largeDrops = 0 then "none" else
      if s.largeDrops = 1 then "2" else s!"2 through {s.largeDrops+1}"
    String.intercalate "\n" [
      s!"{s.row}   classes {s.classes}   covers {s.covers}   components {s.components}",
      s!"Maximal chain lengths {s.lengths}   ranked {s.ranked}",
      s!"Unit drops {s.covers-s.largeDrops}   larger drops {drops}",
      "Orbit\tLabel\tPresentation\tLaw\tDerivations",
      "Largest\t" ++ format s.largest, "Closed\t" ++ format s.closed]

private def arrowJson (e : (String × String) × Nat) : Json :=
  Json.mkObj [("source",toJson e.1.1),("target",toJson e.1.2),("drop",toJson e.2)]

private def diagramJson (h : List Nat) : Json :=
  match dimensions? h with
  | none => asJson h (solve h)
  | some (vs,es) => Json.mkObj [("kind",toJson "finite"),
      ("vertices",toJson (vs.map orbitJson)),("arrows",toJson (es.map arrowJson))]

private def diagramText (h : List Nat) : String :=
  match dimensions? h with
  | none => (solve h).describe
  | some (vs,es) =>
    let vertices := vs.map fun (label,p) ↦
      s!"{label}\t{p.presentation}\t{p.law}\t{p.derivations}"
    let arrows := es.map fun ((a,b),k) ↦ s!"{a}\t{b}\t{k}"
    String.intercalate "\n"
      ([s!"Classes {vs.length}   covers {es.length}", "Label\tPresentation\tLaw\tDerivations"] ++
        vertices ++ ["", "Source\tTarget\tDrop"] ++ arrows)

open FiniteHilbert.Length.Maxima

private def patternText (u : Pattern) : String :=
  let run (i : Nat) : Nat → List String
    | 0 => []
    | 1 => [toString i]
    | k+2 => [s!"{i}^[{k+2}]"]
  let xs := u.start.map toString ++ run 2 u.twos ++ run 1 u.ones
  "(" ++ String.intercalate "," xs ++ ")"

private def resultJson (r : FiniteHilbert.Length.Maxima.Result) : Json :=
  let fs := r.forms.map fun u ↦ Json.mkObj
    [("start",toJson u.start),("twos",toJson u.twos),("ones",toJson u.ones)]
  Json.mkObj [("maximum",toJson r.maximum),("forms",toJson fs)]

private def showMaxima (ns : List String) (json : Bool) : IO Unit := do
  let some lengths := ns.mapM String.toNat?
    | throw <| IO.userError "Use nonnegative integer lengths."
  if lengths.isEmpty then
    throw <| IO.userError "Usage: lake env lean --run Checks/Hasse.lean --maxima 19 86 88"
  if !json then IO.println "Length\tStatistic\tMaximum\tHilbert functions"
  for l in lengths do
    let v := answer .classes l
    let e := answer .covers l
    if json then
      IO.println (Json.mkObj [("length",toJson l),("classes",resultJson v),
        ("covers",resultJson e)]).compress
    else
      for (k,r) in [("Classes",v),("Covers",e)] do
        let hs := if r.forms.isEmpty then "none"
                  else String.intercalate "  " (r.forms.map patternText)
        IO.println s!"{l}\t{k}\t{r.maximum}\t{hs}"

private def parseRat (s : String) : Option ℚ := do
  match s.splitOn "/" with
  | [num] => return (← num.toInt?)
  | [num,den] =>
    let n ← num.toInt?
    let d ← den.toNat?
    guard (d ≠ 0)
    return (n : ℚ) / d
  | _ => none

namespace BinaryQuery
open FiniteHilbert.BinaryForms

private abbrev Roots (d : ℕ) := Fin d → ℚ
private abbrev Query := (d : ℕ) × Roots d × Option (Roots d)

private def parse (args : List (List String)) : Except String Query := do
  let some lists := args.mapM (List.mapM parseRat)
    | throw "Use integers or fractions n/m with positive denominator."
  let u :: tail := lists | throw "Supply a list of at least two factors."
  if u.length < 2 then throw "A binary diagram requires degree at least two."
  match tail with
  | [] => return ⟨u.length,u.get,none⟩
  | [v] =>
    if h : v.length = u.length then
      return ⟨u.length,u.get,some fun i ↦ v.get (Fin.cast h.symm i)⟩
    throw "The two lists must have equal length."
  | _ => throw "Supply one list or a pair of lists."

private def readList (j : Json) : Except String (List String) := do
  (← j.getArr?).toList.mapM fun x => match x with
    | .str s => pure s
    | _ => x.getInt?.map toString

private def readJson (line : String) : Except String Query := do
  let j ← Json.parse line
  let fields := (← j.getArr?).toList
  match fields with
  | .arr _ :: _ => parse (← fields.mapM readList)
  | _ => parse [← readList j]

private def label (k : ℕ) := if k = 0 then "P" else s!"B{k}"

variable {d : ℕ}

private def vertexName (u : Roots d) :=
  match (points u).card with
  | 1 => "P"
  | 2 => label (pairCode u)
  | _ => "top"

private def neighbours (u : Roots d) := ((lowerCodes u).sort (· ≤ ·)).map label

private def vertexJson (u : Roots d) : Json :=
  let s := (points u).card
  let children := neighbours u
  Json.mkObj [
    ("factors",toJson ((List.ofFn u).map toString)),
    ("kind",toJson (vertexName u)),("distinct",toJson s),
    ("presentation",toJson (min 3 s)),("maximal",toJson (min 3 s == min 3 d)),
    ("incoming",(incoming u).elim (toJson "continuum") toJson),
    ("outgoing",toJson children.length),("targets",toJson children)]

private def json (u : Roots d) (v : Option (Roots d)) : Json :=
  let a := answer u (v.getD u)
  let imagesList := a.tuples.map fun t ↦ t.map toString
  Json.mkObj <| [
    ("degree",toJson d),("relation",toJson (relations d)),("output",toJson (outputs d)),
    ("classes",if d ≤ 3 then toJson d else toJson "continuum"),
    ("modality",toJson (d-3)),("source",vertexJson u),
    ("identifications",toJson imagesList)] ++
    match v with
    | none => [("symmetries",toJson imagesList.length)]
    | some w => [("target",vertexJson w),("same",toJson a.sameClass),
        ("forward",toJson a.forward),("backward",toJson a.backward),
        ("arrow",toJson a.arrow),("reverseArrow",toJson a.reverseArrow)]

private def vertexText (u : Roots d) : String :=
  let lower := neighbours u
  let inc := (incoming u).elim "continuum" toString
  let targets := if lower.isEmpty then "none" else String.intercalate ", " lower
  s!"{vertexName u}    distinct {(points u).card}    incoming {inc}    outgoing {targets}"

private def text (u : Roots d) (v : Option (Roots d)) : String :=
  let a := answer u (v.getD u)
  let count := if d ≤ 3 then toString d else "continuum"
  let lines := [
    s!"H = {relations d} or {outputs d}    classes {count}    modality {d-3}",
    s!"Source    {vertexText u}"]
  let info := match v with
    | none => [s!"Projective symmetries on the support    {a.tuples.length}"]
    | some w =>
      let status :=
        if a.sameClass then "Isomorphic"
        else if a.arrow then "Source covers target"
        else if a.reverseArrow then "Target covers source"
        else if a.forward then "Source specializes to target through a middle class"
        else if a.backward then "Target specializes to source through a middle class"
        else "Incomparable"
      [s!"Target    {vertexText w}",status]
  String.intercalate "\n" <| lines ++ info ++ a.tuples.map fun row ↦
    "  " ++ String.intercalate " " (row.map toString)

def showOne (args : List String) (asJson : Bool) : IO Unit := do
  match parse (args.splitOn "--to") with
  | .error msg => throw (IO.userError msg)
  | .ok ⟨_,u,v⟩ => IO.println (if asJson then (json u v).compress else text u v)

def batch : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let out := match readJson line with
      | .error msg => Json.mkObj [("error",toJson msg)]
      | .ok ⟨_,u,v⟩ => json u v
    IO.println out.compress

inductive TablesMode where
  | split
  | monic
  | form

def TablesMode.kind : TablesMode → String
  | .split => "binary-tables"
  | .monic => "monic-tables"
  | .form => "form-tables"

private def tableData (mode : TablesMode) (xs : List String) : Except String
    (ℕ × Option ℕ × FiniteHilbert.BinaryForms.Tables) := do
  let some ts := xs.mapM parseRat
    | throw "Use integers or fractions n/m with positive denominator."
  if ts.length < 2 then throw "Supply at least two factors or two binomial coefficients."
  match mode with
  | .split => return (ts.length,none,splitTables ts.get)
  | .monic => return (ts.length,none,coefficientTables ts)
  | .form =>
    if ts.length < 3 then throw "Include all d+1 binomial coefficients with d at least two."
    let d := ts.length-1
    let some (s,p) := formTables? d (fun i ↦ ts.getD i 0)
      | throw "The zero form does not specify an isomorphism class."
    return (d,some s,p)

private def tablesOut (mode : TablesMode) (d : ℕ) (shear : Option ℕ) (p : FiniteHilbert.BinaryForms.Tables) : Json :=
  Json.mkObj <| (shear.toList.map fun s ↦ ("shear",toJson s)) ++
    [("kind",toJson mode.kind),("degree",toJson d),("multiplier",toJson p.multiplier),
    ("scaled",toJson p.scaled),
    ("relation",tableJson p.relation ("hilbert",toJson (relations d))),
    ("output",tableJson p.output ("hilbert",toJson (outputs d)))]

private def tablesText (d : ℕ) (shear : Option ℕ) (p : FiniteHilbert.BinaryForms.Tables) : String :=
  let block := fun (h : List ℕ) (t : FiniteHilbert.SparseTable) ↦
    s!"H = {h}    radical basis e0 through e{t.rank-1}" :: productLines t
  String.intercalate "\n" <|
    (shear.toList.map fun s ↦ s!"Shear Y ↦ Y + {s}X") ++
    [s!"Multiplier {p.multiplier}    scaled binomial coordinates {p.scaled}",
     "Products commute. Unlisted products vanish."] ++
    block (relations d) p.relation ++ block (outputs d) p.output

def showTables (mode : TablesMode) (args : List String) (asJson : Bool) : IO Unit := do
  match tableData mode args with
  | .error msg => throw (IO.userError msg)
  | .ok (d,s,p) => IO.println (if asJson then (tablesOut mode d s p).compress else tablesText d s p)

def tablesBatch (mode : TablesMode) : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let out := match Json.parse line >>= readList >>= tableData mode with
      | .error msg => Json.mkObj [("error",toJson msg)]
      | .ok (d,s,p) => tablesOut mode d s p
    IO.println out.compress

end BinaryQuery

namespace FormQuery
open FiniteHilbert.BinaryForms FiniteHilbert.Moments

private structure Vertex (d : ℕ) where
  coefficients : List ℚ
  shear : ℕ
  sys : FiniteHilbert.Moments.System d ℚ

private abbrev Query := (d : ℕ) × Vertex d × Option (Vertex d)

private def vertex (d : ℕ) (xs : List ℚ) : Except String (Vertex d) := do
  if xs.length != d+1 then throw "The two forms must have equal degree."
  let b := fun i ↦ xs.getD i 0
  let some s := pivot? d b | throw "The zero form has no vertex."
  let some sys := prepare d b | throw "The zero form has no vertex."
  return ⟨xs,s,sys⟩

private def parse (monic : Bool) (args : List (List String)) : Except String Query := do
  let some lists := args.mapM (List.mapM parseRat)
    | throw "Use integers or fractions n/m with positive denominator."
  let full := if monic then lists.map (fun xs ↦ (1 : ℚ) :: xs) else lists
  let b :: tail := full | throw "Supply one form or a pair of forms."
  if b.length < 3 then throw "A binary diagram requires degree at least two."
  let d := b.length-1
  let v ← vertex d b
  match tail with
  | [] => return ⟨d,v,none⟩
  | [c] => return ⟨d,v,some (← vertex d c)⟩
  | _ => throw "Supply one form or a pair of forms."

private def readLine (monic : Bool) (line : String) : Except String Query := do
  let j ← Json.parse line
  let fields := (← j.getArr?).toList
  match fields with
  | .arr _ :: _ => parse monic (← fields.mapM BinaryQuery.readList)
  | _ => parse monic [← BinaryQuery.readList j]

variable {d : ℕ}

private def kind (s : Incidence d) :=
  match s.count with
  | 1 => "P"
  | 2 => BinaryQuery.label s.pair
  | _ => "top"

private def lower (s : Incidence d) := (s.lower.sort (· ≤ ·)).map BinaryQuery.label

private def counts (d : ℕ) (ls : List ℕ) : List (ℕ × ℕ) :=
  (List.range d).filterMap fun i ↦
    let n := FiniteHilbert.Dense.blocks ls (i+1)
    if n == 0 then none else some (i+1,n)

private def grid (v : Vertex d) : List (List String) :=
  v.sys.signature.map (List.map toString)

private def law (s : Incidence d) (h : List ℕ) :=
  s.dimension + FiniteHilbert.Presentation.offset h

private def vertexJson (key : Bool) (v : Vertex d) : Json :=
  let ls := v.sys.layers
  let s := fromLayers d ls
  let blocks := (counts d ls).map fun (m,n) ↦ Json.mkObj [("multiplicity",toJson m),("count",toJson n)]
  let targets := lower s
  Json.mkObj <| [
    ("coefficients",toJson (v.coefficients.map toString)),("shear",toJson v.shear),
    ("kind",toJson (kind s)),("distinct",toJson s.count),("blocks",toJson blocks),
    ("maximal",toJson s.maximal),("presentation",toJson s.dimension),
    ("relationLaw",toJson (law s (relations d))),("outputLaw",toJson (law s (outputs d))),
    ("incoming",s.incoming.elim (toJson "continuum") toJson),
    ("sourceDimension",toJson s.sourceDimension),
    ("outgoing",toJson targets.length),("targets",toJson targets)] ++
    if key then [("signature",toJson (grid v))] else []

private def json (key : Bool) (u : Vertex d) (v : Option (Vertex d)) : Json :=
  Json.mkObj <| [
    ("degree",toJson d),("relation",toJson (relations d)),("output",toJson (outputs d)),
    ("classes",if d ≤ 3 then toJson d else toJson "continuum"),("modality",toJson (d-3)),
    ("source",vertexJson key u)] ++
    match v with
    | none => []
    | some w =>
      let a := u.sys.answer w.sys
      [("target",vertexJson key w),("same",toJson a.sameClass),
       ("forward",toJson a.forward),("backward",toJson a.backward),
       ("arrow",toJson a.arrow),("reverseArrow",toJson a.reverseArrow)]

private def vertexText (key : Bool) (name : String) (v : Vertex d) : List String :=
  let ls := v.sys.layers
  let s := fromLayers d ls
  let inc := s.incoming.elim "continuum" toString
  let dim := s.sourceDimension.elim "empty" toString
  let ms := String.intercalate ", " ((counts d ls).map fun (m,n) ↦ s!"{m} × {n}")
  let targets := if s.lower = ∅ then "none" else String.intercalate ", " (lower s)
  [s!"{name}    {kind s}    shear {v.shear}    distinct {s.count}    multiplicity × count  {ms}",
   s!"  Presentation {s.dimension}    law (relation) {law s (relations d)}    law (output) {law s (outputs d)}    maximal {s.maximal}",
   s!"  Incoming {inc}    dimension of sources {dim}    outgoing {targets}"] ++
    if key then ["  Signature rows, starting at zero"] ++ (grid v).map (fun r ↦ "    " ++ String.intercalate " " r)
    else []

private def text (key : Bool) (u : Vertex d) (v : Option (Vertex d)) : String :=
  let count := if d ≤ 3 then toString d else "continuum"
  let lines := [s!"H = {relations d} or {outputs d}    classes {count}    modality {d-3}"]
  String.intercalate "\n" <| lines ++ vertexText key "Source" u ++
    match v with
    | none => []
    | some w =>
      let a := u.sys.answer w.sys
      let status :=
        if a.sameClass then "Isomorphic"
        else if a.arrow then "Source covers target"
        else if a.reverseArrow then "Target covers source"
        else if a.forward then "Source specializes to target through an intermediate class"
        else if a.backward then "Target specializes to source through an intermediate class"
        else "Incomparable"
      vertexText key "Target" w ++ [status]

def showOne (monic key asJson : Bool) (args : List String) : IO Unit := do
  match parse monic (args.splitOn "--to") with
  | .error msg => throw (IO.userError msg)
  | .ok ⟨_,u,v⟩ => IO.println (if asJson then (json key u v).compress else text key u v)

def batch (monic key : Bool) : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let out := match readLine monic line with
      | .error msg => Json.mkObj [("error",toJson msg)]
      | .ok ⟨_,u,v⟩ => json key u v
    IO.println out.compress


/- A coefficient table and (optionally) a marked representative. -/

private structure RootData where
  root : ℚ
  multiplicity : ℕ
  vector : List ℚ
  form : List ℚ
  tables : Option (ℕ × FiniteHilbert.BinaryForms.Tables)

private structure Model where
  degree : ℕ
  point : ℕ
  row : List ℚ
  mixed : Grid ℚ
  blocks : List (ℕ × List ℚ)
  data : Option RootData

private inductive MarkRequest
  | first
  | atRoot (z : ℚ)
  | bySize (m : ℕ)

private def inspectModel (v : Vertex d) (tables : Bool) (req : MarkRequest) : Except String Model := do
  let (t,B) := v.sys.model
  let rows := factors d B
  let levels := (List.range d).filterMap fun j ↦
    let q := rows.getD j []
    if q.length > 1 then some (j+1,q) else none
  let r ← match req with
    | .first => pure ((choices d rows).head?.map Prod.snd)
    | .atRoot z => pure (some z)
    | .bySize m => do
      if m = 0 || d < m then throw "Use a multiplicity between 1 and d."
      let q := rows.getD (m-1) []
      if q.length ≤ 1 then throw "This multiplicity does not occur."
      let some z := linearAt rows m
        | throw "More than one class has this multiplicity. Select a rational root with --at."
      pure (some z)
  let a : Model := ⟨d,t,B.headD [],B.drop 1,levels,none⟩
  let some z := r | return a
  if value B z != 0 then throw "The supplied number is not a root of the equation."
  let x := readVector d B z
  let b := coordinates d B z
  let p ← if tables then do
      let some p := modelTables? d B z | throw "Unable to read the representative."
      pure (some p)
    else pure none
  return { a with data := some ⟨z,markIndex d B z,List.ofFn x,List.ofFn (fun i : Fin (d+1) ↦ b i),p⟩ }

private def modelQuery (monic tables : Bool) (xs : List String) (req : MarkRequest) : Except String Model := do
  let ⟨_,v,_⟩ ← parse monic [xs]
  inspectModel v tables req

private def selectNumber (s : String) : Except String MarkRequest := do
  let some z := parseRat s | throw "Use a rational root."
  return .atRoot z

private def modelArgs (monic tables : Bool) (args : List String) : Except String Model := do
  match args.splitOn "--mark" with
  | [xs,[m]] =>
    let some k := m.toNat? | throw "Use a positive integer multiplicity."
    modelQuery monic tables xs (.bySize k)
  | [xs] =>
    match xs.splitOn "--at" with
    | [b] => modelQuery monic tables b .first
    | [b,[s]] => modelQuery monic tables b (← selectNumber s)
    | _ => throw "Supply a single root after --at."
  | _ => throw "Supply a single multiplicity after --mark."

private def modelJson (a : Model) : Json :=
  let str := fun xs : List ℚ ↦ toJson (xs.map toString)
  let blocks := a.blocks.map fun (m,q) ↦ Json.mkObj [
    ("multiplicity",toJson m),("classes",toJson (q.length-1)),("equation",str q)]
  Json.mkObj <| [
    ("degree",toJson a.degree),("point",toJson a.point),("markedClasses",toJson a.mixed.length),
    ("equation",str a.row),("traces",toJson (a.mixed.map str)),("factors",toJson blocks)] ++
    match a.data with
    | none => []
    | some p =>
      [("root",toJson (toString p.root)),("multiplicity",toJson p.multiplicity),
       ("vector",str p.vector),("form",str p.form)] ++
      p.tables.toList.map fun (s,q) ↦
        ("tables",BinaryQuery.tablesOut .form a.degree (some s) q)

private def modelText (a : Model) : String :=
  let line := fun xs : List ℚ ↦ String.intercalate " " (xs.map toString)
  let rows := [s!"Degree {a.degree}    separating argument {a.point}    marked classes {a.mixed.length}",
    "Equation, constant coefficient first",s!"  {line a.row}",
    "Trace rows, unit weight then marked coordinates"] ++
    (a.mixed.map fun row ↦ "  " ++ line row) ++
    ["Factors by multiplicity, constant coefficient first"] ++
    a.blocks.map fun (m,q) ↦ s!"  m = {m}    classes {q.length-1}    {line q}"
  String.intercalate "\n" <| rows ++ match a.data with
    | none => ["Use --at with a rational root to recover a marked representative."]
    | some p =>
      [s!"Root {p.root}    multiplicity {p.multiplicity}",s!"Marked vector    {line p.vector}",s!"Binomial coordinates    {line p.form}"] ++
        p.tables.toList.map fun (s,q) ↦ BinaryQuery.tablesText a.degree (some s) q

def showModel (monic tables asJson : Bool) (args : List String) : IO Unit := do
  match modelArgs monic tables args with
  | .error msg => throw (IO.userError msg)
  | .ok a => IO.println (if asJson then (modelJson a).compress else modelText a)

private def modelLine (monic tables : Bool) (line : String) : Except String Model := do
  let j ← Json.parse line
  match (← j.getArr?).toList with
  | [xs@(.arr _),o@(.obj _)] =>
    let m ← o.getObjValAs? Nat "multiplicity"
    modelQuery monic tables (← BinaryQuery.readList xs) (.bySize m)
  | [xs@(.arr _),z] =>
    let [s] ← BinaryQuery.readList (.arr #[z]) | throw "Supply one rational root."
    modelQuery monic tables (← BinaryQuery.readList xs) (← selectNumber s)
  | _ => modelQuery monic tables (← BinaryQuery.readList j) .first

def models (monic tables : Bool) : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let out := match modelLine monic tables line with
      | .error msg => Json.mkObj [("error",toJson msg)]
      | .ok a => modelJson a
    IO.println out.compress

end FormQuery

/-- Common text, JSON and batch entry points for finite diagram samples. -/
structure TestPanel where
  kind : String
  text : Bool → ℕ → String
  json : Bool → ℕ → Json

namespace TestPanel

def make {α : Type} (kind hilbert heading : String) (name : α → String)
    (base : List α) (panel : Bool → ℕ → List α) (size : Bool → ℕ → ℕ)
    (textRow : α → String) (jsonRow : α → Json) : TestPanel where
  kind := kind
  text named n :=
    let params := if named then "Parameters " ++ String.intercalate ", " (base.map name)
      else "Sentences without parameters"
    String.intercalate "\n" ([
      s!"H = {hilbert}    quantifier depth {n}    minimum {size named n}",
      params, heading] ++ (panel named n).map textRow)
  json named n := Json.mkObj [
    ("kind",toJson (kind ++ "-test")),("depth",toJson n),
    ("parameters",toJson (if named then base.map name else [])),
    ("minimum",toJson (size named n)),("vertices",toJson ((panel named n).map jsonRow))]

def showTest (s : TestPanel) (args : List String) (asJson : Bool) : IO Unit := do
  let some (n,named) := (do
    match args with
    | [n] => return (← n.toNat?,false)
    | [n,"--named"] => return (← n.toNat?,true)
    | _ => none : Option (Nat × Bool))
    | throw <| IO.userError s!"Use --{s.kind}-test DEPTH [--named]."
  IO.println (if asJson then (s.json named n).compress else s.text named n)

private def parseTest (line : String) : Except String (Nat × Bool) := do
  let [n,b] := (← (← Json.parse line).getArr?).toList
    | throw "Use [depth, named] with a nonnegative integer and a Boolean."
  return (← n.getNat?,← b.getBool?)

def tests (s : TestPanel) : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let out := match parseTest line with
      | .error msg => Json.mkObj [("error",toJson msg)]
      | .ok (n,named) => s.json named n
    IO.println out.compress

end TestPanel

namespace QuarticQuery
open FiniteHilbert.TerminalQuartic

private def parseTuple (args : List String) : Except String Input := do
  let some [a,b,c,d,e] := args.mapM parseRat
    | throw "Use five binomial coefficients a b c d e, each an integer or a fraction n/m with m > 0."
  return ⟨a,b,c,d,e⟩

private def name : Label → String
  | .pure => "P"
  | .triple => "T"
  | .double => "D"
  | .regular none => "R(infinity)"
  | .regular (some t) => s!"R({t})"

private def sourceCount (l : Label) : String := l.incoming.elim "continuum" toString

inductive Side where
  | functional
  | relation

def Side.kind : Side → String
  | .functional => "quartic"
  | .relation => "quartic-relation"

def Side.hilbert : Side → String
  | .functional => "(1,2,3,4,1)"
  | .relation => "(1,2,3,4,4)"

def Side.report (s : Side) (l : Label) : Dimensions × FiniteHilbert.SparseTable :=
  match s with
  | .functional => (l.dimensions,l.table.sparse)
  | .relation => (Relation.dimensionReport l,(Relation.tableZ l).sparse)

private def text (s : Side) (l : Label) : String :=
  let (d,t) := s.report l
  let out := if l.targets.isEmpty then "none" else String.intercalate ", " (l.targets.map name)
  String.intercalate "\n" ([
    s!"H = {s.hilbert}    complex class {name l}",
    s!"Incoming {sourceCount l}    outgoing {l.targets.length}    targets {out}",
    s!"Presentation {d.presentation}    law {d.law}    derivations {d.derivations}",
    s!"Radical basis e0 through e{t.rank - 1}. Products commute. Unlisted products vanish."] ++
    productLines t)

private def json (s : Side) (l : Label) : Json :=
  let (d,t) := s.report l
  Json.mkObj [
    ("kind",toJson s.kind),("label",toJson (name l)),
    ("incoming",l.incoming.elim (toJson "continuum") toJson),
    ("outgoing",toJson l.targets.length),("targets",toJson (l.targets.map name)),
    ("presentation",toJson d.presentation),("law",toJson d.law),
    ("derivations",toJson d.derivations),
    ("table",tableJson t ("label",toJson (name l)))]

private def readJson (line : String) : Except String Input := do
  let fields ← (← Json.parse line).getArr?
  let args ← fields.toList.mapM fun j => match j with
    | .str s => pure s
    | _ => j.getInt?.map toString
  parseTuple args

def batch (s : Side) : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let out := match readJson line with
      | .error msg => Json.mkObj [("error",toJson msg)]
      | .ok x => match x.classify with
        | none => Json.mkObj [("kind",toJson "zero")]
        | some l => json s l
    IO.println out.compress

def showOne (s : Side) (args : List String) (asJson : Bool) : IO Unit := do
  let .ok x := parseTuple args
    | throw <| IO.userError s!"Use --{s.kind} a b c d e with integer or rational binomial coefficients."
  match x.classify with
  | none =>
    if asJson then IO.println (Json.mkObj [("kind",toJson "zero")]).compress
    else IO.println s!"The zero quartic has no class at H = {s.hilbert}."
  | some l => IO.println (if asJson then (json s l).compress else text s l)

private def testRow (s : Side) (l : Label) : Json :=
  let (d,t) := s.report l
  Json.mkObj [
    ("label",toJson (name l)),("targets",toJson (l.targets.map name)),
    ("presentation",toJson d.presentation),("law",toJson d.law),
    ("derivations",toJson d.derivations),
    ("table",tableJson t ("label",toJson (name l)))]

def sampleTest (s : Side) : TestPanel :=
  TestPanel.make s.kind s.hilbert "Class    presentation    law    derivations    targets"
    name base panel panelSize (fun l ↦
      let (d,_) := s.report l
      let ts := if l.targets.isEmpty then "none" else String.intercalate ", " (l.targets.map name)
      s!"{name l}    {d.presentation}    {d.law}    {d.derivations}    {ts}") (testRow s)

end QuarticQuery

namespace PencilQuery
open FiniteHilbert.BinaryPencil

private def parse (args : List String) : Except String Input := do
  let some [a,b,c,d,e,f,g,h] := args.mapM parseRat
    | throw "Use two rows of four coefficients in order x³, x²y, xy², y³. Enter integers or fractions n/m with m > 0."
  return ⟨⟨a,b,c,d⟩,⟨e,f,g,h⟩⟩

private def name : Label → String
  | .pure => "P"
  | .triple => "T"
  | .plus => "D+"
  | .minus => "D-"
  | .regular none => "R(infinity)"
  | .regular (some t) => s!"R({t})"

private def names (ls : List Label) : String :=
  if ls.isEmpty then "none" else String.intercalate ", " (ls.map name)

private def coordinates (x : Input) : List String :=
  let q := x.quartic
  [q.a,q.b,q.c,q.d,q.e,x.sign].map toString

private def text (x : Input) (l : Label) : String :=
  let d := l.dimensions
  let src := l.sources.elim "all regular classes" names
  String.intercalate "\n" ([
    s!"H = (1,2,3,2)    complex class {name l}",
    s!"Signed quartic (a,b,c,d,e,k) = ({String.intercalate ", " (coordinates x)})",
    s!"Quartic class {QuarticQuery.name l.quartic}    opposite sign {name l.flip}",
    s!"Immediate sources {src}    immediate targets {names l.targets}",
    s!"Presentation {d.presentation}    law {d.law}    derivations {d.derivations}",
    "Integral representative in the radical basis x, y, x², xy, y², x³, x²y.",
    "Products commute. Unlisted products vanish."] ++ productLines l.table.sparse)

private def json (x : Input) : Json :=
  match x.classify with
  | none => Json.mkObj [("kind",toJson "rank-deficient")]
  | some l =>
    let d := l.dimensions
    Json.mkObj [
      ("kind",toJson "cubic-pencil"),("label",toJson (name l)),
      ("coordinates",toJson (coordinates x)),("quartic",toJson (QuarticQuery.name l.quartic)),
      ("opposite",toJson (name l.flip)),("incoming",l.incoming.elim (toJson "continuum") toJson),
      ("sources",l.sources.elim (toJson "all regular") fun ls ↦ toJson (ls.map name)),
      ("outgoing",toJson l.targets.length),("targets",toJson (l.targets.map name)),
      ("presentation",toJson d.presentation),("law",toJson d.law),
      ("derivations",toJson d.derivations),
      ("table",tableJson l.table.sparse ("label",toJson (name l)))]

private def read (line : String) : Except String Input := do
  let fields := (← (← Json.parse line).getArr?).toList
  let values ← match fields with
    | [.arr a,.arr b] => do
      unless a.size == 4 && b.size == 4 do throw "Each row needs four coefficients."
      pure (a.toList ++ b.toList)
    | _ => pure fields
  let args ← values.mapM fun j => match j with
    | .str s => pure s
    | _ => j.getInt?.map toString
  parse args

def batch : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let out := match read line with
      | .error msg => Json.mkObj [("error",toJson msg)]
      | .ok x => json x
    IO.println out.compress

def showOne (args : List String) (asJson : Bool) : IO Unit := do
  match parse args with
  | .error msg => throw <| IO.userError msg
  | .ok x =>
    if asJson then IO.println (json x).compress
    else match x.classify with
    | none => IO.println "Rank below two. This matrix gives no class at H = (1,2,3,2)."
    | some l => IO.println (text x l)

def sampleTest : TestPanel :=
  TestPanel.make "cubic-pencil" "(1,2,3,2)" "Class    presentation    law    derivations    targets"
    name Sample.base Sample.panel Sample.panelSize (fun l ↦
      let d := l.dimensions
      s!"{name l}    {d.presentation}    {d.law}    {d.derivations}    {names l.targets}")
    fun l ↦
      let d := l.dimensions
      Json.mkObj [
        ("label",toJson (name l)),("targets",toJson (l.targets.map name)),
        ("presentation",toJson d.presentation),("law",toJson d.law),
        ("derivations",toJson d.derivations),
        ("table",tableJson l.table.sparse ("label",toJson (name l)))]

end PencilQuery

namespace PlaneQuery
open FiniteHilbert.TernaryCubic FiniteHilbert.TernaryCubic.Input

private def parse (args : List String) : Except String (Data ℚ) := do
  let some [a,b,c,d,e,f,g,h,i,j] := args.mapM parseRat
    | throw "Enter ten integers or fractions n/m with m > 0, in order x³, x²y, x²z, xy², xyz, xz², y³, y²z, yz², z³."
  return ![a,b,c,d,e,f,g,h,i,j]

private def name : Label → String
  | .pure => "P"
  | .double => "D"
  | .concurrent => "L"
  | .triangle => "F"
  | .tangent => "G"
  | .secant => "S"
  | .cusp => "C"
  | .regular none => "W(infinity)"
  | .regular (some t) => if t = -27/4 then "N" else s!"W({t})"

private def names (ls : List Label) : String :=
  if ls.isEmpty then "none" else String.intercalate ", " (ls.map name)

private def coords (x : Triple ℚ) : List String := [x.1,x.2.1,x.2.2].map toString

private def model (l : Label) : List String := (List.ofFn l.model).map toString

private def text (c : Data ℚ) (p : Probe) : String :=
  let l := p.label
  let a := l.dims relH
  let b := l.dims outH
  let s := l.sources.elim "all W(t), including N" names
  let x : Triple ℚ := Input.grid p.index
  String.intercalate "\n" ([
    s!"Complex class {name l}    smooth {l.smooth}    orbit dimension in projective space {l.presentation}",
    s!"Affine rank {p.dimension}    i = {p.i}    j = {p.j}",
    s!"Sample ({String.intercalate ", " (coords x)})    f = {Input.polynomial c x}",
    s!"Immediate sources {s}    immediate targets {names l.targets}",
    s!"H = (1,3,6,9)    law {a.law}    derivations {a.derivations}",
    s!"H = (1,3,6,1)    law {b.law}    derivations {b.derivations}",
    "Canonical coefficients in order x³, x²y, x²z, xy², xyz, xz², y³, y²z, yz², z³",
    String.intercalate " " (model l),
    s!"Integral tables of the input. Denominator product {Input.denom c}, pivot index {(Input.pivot c).val}.",
    "Basis starts with x, y, z, x², xy, xz, y², yz, z². Products commute. Unlisted products vanish.",
    "Relation profile (rank 18)"] ++ productLines (Input.relations c) ++
    ["Output profile (rank 10)"] ++ productLines (Input.outputs c))

private def dimsJson (d : Dimensions) : Json :=
  Json.mkObj [("law",toJson d.law),("derivations",toJson d.derivations)]

private def json (c : Data ℚ) : Json :=
  match probe c with
  | none => Json.mkObj [("kind",toJson "zero")]
  | some p =>
    let l := p.label
    let x : Triple ℚ := Input.grid p.index
    Json.mkObj [
      ("kind",toJson "plane-cubic"),("label",toJson (name l)),("smooth",toJson l.smooth),
      ("model",toJson (model l)),("affineRank",toJson p.dimension),
      ("i",toJson (toString p.i)),("j",toJson (toString p.j)),
      ("sample",toJson (coords x)),("value",toJson (toString (Input.polynomial c x))),
      ("sources",l.sources.elim (toJson "all regular") fun ls ↦ toJson (ls.map name)),
      ("incoming",l.incoming.elim (toJson "continuum") toJson),
      ("targets",toJson (l.targets.map name)),("outgoing",toJson l.targets.length),
      ("presentation",toJson l.presentation),
      ("relation",dimsJson (l.dims relH)),("output",dimsJson (l.dims outH)),
      ("denominatorProduct",toJson (Input.denom c)),("pivot",toJson (Input.pivot c).val),
      ("relationTable",tableJson (Input.relations c) ("label",toJson (name l))),
      ("outputTable",tableJson (Input.outputs c) ("label",toJson (name l)))]

private def read (line : String) : Except String (Data ℚ) := do
  let fields := (← (← Json.parse line).getArr?).toList
  let args ← fields.mapM fun j => match j with
    | .str s => pure s
    | _ => j.getInt?.map toString
  parse args

def batch : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let out := match read line with
      | .error msg => Json.mkObj [("error",toJson msg)]
      | .ok x => json x
    IO.println out.compress

def showOne (args : List String) (asJson : Bool) : IO Unit := do
  match parse args with
  | .error msg => throw <| IO.userError msg
  | .ok x =>
    if asJson then IO.println (json x).compress
    else match probe x with
    | none => IO.println "The zero form gives no class for these profiles."
    | some l => IO.println (text x l)

def sampleTest : TestPanel :=
  TestPanel.make "plane-cubic" "(1,3,6,9) and (1,3,6,1)"
    "Class    presentation    law/derivations (relation)    law/derivations (output)    targets"
    name base panel panelSize (fun l ↦
      let a := l.dims relH
      let b := l.dims outH
      s!"{name l}    {l.presentation}    {a.law}/{a.derivations}    {b.law}/{b.derivations}    {names l.targets}")
    fun l ↦ Json.mkObj [
      ("label",toJson (name l)),("targets",toJson (l.targets.map name)),
      ("model",toJson (model l)),("presentation",toJson l.presentation),
      ("relation",dimsJson (l.dims relH)),("output",dimsJson (l.dims outH)),
      ("denominatorProduct",toJson (Input.denom l.model)),("pivot",toJson (Input.pivot l.model).val),
      ("relationTable",tableJson (Input.relations l.model) ("label",toJson (name l))),
      ("outputTable",tableJson (Input.outputs l.model) ("label",toJson (name l)))]

end PlaneQuery

namespace QuaternaryQuery
open FiniteHilbert.Segre.Four

-- Index the fixed vectors once. Repeated evaluation of nested Fin.cons
-- expressions is expensive in the Lean interpreter.
private structure FixedRow where
  name : String
  p : ℕ
  targets : List Label
  below : List Label

private def fixedRows : Array FixedRow := Array.ofFn fun i : Fin 21 ↦
  ⟨coreOrder.name i, fixedDim i, (Label.core i).targets, (Label.core i).below⟩

private def fixedRow (i : Fin 21) : FixedRow :=
  fixedRows[i.val]'(by simp [fixedRows])

private def data (l : Label) : FixedRow :=
  match l with
  | .core i => fixedRow i
  | .moving _ => ⟨"",l.presentation,l.targets,(.core 1) :: (fixedRow 1).below⟩

private theorem fixedRow_eq (i : Fin 21) :
    fixedRow i = ⟨coreOrder.name i, fixedDim i, (Label.core i).targets,
      (Label.core i).below⟩ := by
  simp [fixedRow, fixedRows]

private theorem data_eq (l : Label) :
    (data l).p = l.presentation ∧ (data l).targets = l.targets ∧
      (data l).below = l.below := by
  cases l with
  | core i => rw [data,fixedRow_eq]; exact ⟨rfl,rfl,rfl⟩
  | moving t => rw [data,fixedRow_eq]; exact ⟨rfl,rfl,rfl⟩

private def name : Label → String
  | .core i => (fixedRow i).name
  | .moving t => match t.val with
    | none => "G(infinity)"
    | some x => s!"G({x})"

private def names (ls : List Label) : String :=
  if ls.isEmpty then "none" else String.intercalate ", " (ls.map name)

private def dimsJson (d : Dimensions) : Json :=
  Json.mkObj [("law",toJson d.law),("derivations",toJson d.derivations)]

-- Label.exact_rows and Sample.panel_closed apply except at free depth one.
private def retained (short : Bool) (l : Label) : List Label :=
  if short then (data l).targets.filter (· ∈ Sample.thin) else (data l).targets

private def induced (short : Bool) (l : Label) : List Label :=
  if short then
    (data l).below.filter fun b ↦ decide (b ∈ Sample.thin) &&
      (data l).below.all (fun z ↦ decide (z ∉ Sample.thin ∨ b ∉ (data z).below))
  else (data l).targets

private theorem short_eq (l : Label) :
    retained true l = l.inherited Sample.thin ∧ induced true l = l.coversIn Sample.thin := by
  simp only [retained,induced,Label.inherited,Label.coversIn,ite_true,(data_eq _).2.1,
    (data_eq _).2.2]
  exact ⟨trivial,trivial⟩

private def entries (A : Gram ℤ) : List ℤ :=
  [A.a00,A.a01,A.a02,A.a03,A.a11,A.a12,A.a13,A.a22,A.a23,A.a33]

private def parse (s : String) : Except String Label := do
  if let some l := Sample.base.find? (fun l ↦ name l == s) then return l
  if s == "G(infinity)" then return .moving ⟨none,by decide⟩
  unless s.startsWith "G(" && s.endsWith ")" do
    throw "Use R0 through R11, D, E0 through E7, G(infinity) or G(t) for rational t."
  let some t := parseRat ((s.drop 2).dropRight 1)
    | throw "Use an integer or a rational number with positive denominator inside G(...)."
  if h : some t ≠ some (-27/64) then return .moving ⟨some t,h⟩
  throw "The value -27/64 has a repeated root. Use R0 or R3 for the two pencils of that type."

private def model (l : Label) : List (String × Json) :=
  [("matrices",toJson [entries l.matrices.A,entries l.matrices.B]),
   ("outputTable",tableJson l.outputTable.sparse ("label",toJson (name l))),
   ("relationTable",tableJson l.relationTable.sparse ("label",toJson (name l)))]

private def row (short : Bool) (l : Label) : Json :=
  let r := data l
  Json.mkObj <| model l ++ [
    ("label",toJson (name l)),("presentation",toJson r.p),
    ("output",dimsJson (dimensionData [1,4,2] r.p)),("relation",dimsJson (dimensionData [1,4,8] r.p)),
    ("targets",toJson (r.targets.map name)),("below",toJson (r.below.map name)),
    ("inherited",toJson ((retained short l).map name)),("covers",toJson ((induced short l).map name))]

private def modelText (l : Label) : String :=
  let r := data l
  let a := dimensionData [1,4,2] r.p
  let b := dimensionData [1,4,8] r.p
  String.intercalate "\n" ([
    s!"{name l}    presentation {r.p}    targets {names r.targets}",
    s!"Strictly below    {names r.below}",
    "Upper triangles in the order 00 01 02 03 11 12 13 22 23 33",
    s!"A    {entries l.matrices.A}",s!"B    {entries l.matrices.B}",
    "Products commute. Unlisted radical products vanish.",
    s!"H = (1,4,2)    law {a.law}    derivations {a.derivations}    e0 through e5"] ++
    productLines l.outputTable.sparse ++
    [s!"H = (1,4,8)    law {b.law}    derivations {b.derivations}    e0 through e11"] ++
    productLines l.relationTable.sparse)

private def readLabel (line : String) : Except String Label := do
  match ← Json.parse line with
  | .str s | .arr #[.str s] => parse s
  | _ => throw "Supply one quaternary label as a string."

def batch : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let out := match readLabel line with
      | .error msg => Json.mkObj [("error",toJson msg)]
      | .ok l => row false l
    IO.println out.compress

def showOne (args : List String) (asJson : Bool) : IO Unit := do
  let [s] := args | throw <| IO.userError "Supply one quaternary label."
  match parse s with
  | .error msg => throw <| IO.userError msg
  | .ok l => IO.println (if asJson then (row false l).compress else modelText l)

private def line (short : Bool) (l : Label) : String :=
  let r := data l
  let a := dimensionData [1,4,2] r.p
  let b := dimensionData [1,4,8] r.p
  s!"{name l}    {r.p}    {a.law}/{a.derivations}    {b.law}/{b.derivations}    " ++
    s!"{names r.targets}    {names (retained short l)}    {names (induced short l)}"

private def mode (lower named : Bool) : Sample.Mode :=
  if named then .named else if lower then .lower else .free

def sampleTest (lower : Bool) : TestPanel where
  kind := if lower then "quaternary-pencil-lower" else "quaternary-pencil"
  text named n :=
    let m := mode lower named
    let ls := Sample.panel m n
    let params := if named then "Parameters " ++ names Sample.base else "Sentences without parameters"
    let closed := if lower || named || n != 1 then "lower set" else "not a lower set"
    String.intercalate "\n" ([
      s!"H = (1,4,2) and (1,4,8)    quantifier depth {n}    minimum {Sample.panelSize m n}",
      s!"{params}    {closed}",
      "Class    presentation    law/derivations (output)    law/derivations (relation)    " ++
        "full targets    inherited arrows    covers in sample"] ++ ls.map (line (!lower && !named && n == 1)))
  json named n :=
    let m := mode lower named
    let ls := Sample.panel m n
    Json.mkObj [
      ("kind",toJson (if lower then "quaternary-pencil-lower-test" else "quaternary-pencil-test")),
      ("depth",toJson n),("parameters",toJson (if named then Sample.base.map name else [])),
      ("minimum",toJson (Sample.panelSize m n)),("lower",toJson (lower || named || n != 1)),
      ("vertices",toJson (ls.map (row (!lower && !named && n == 1))))]

private abbrev Pair4 := Gram ℚ × Gram ℚ

private def parsePair (args : List String) : Except String Pair4 := do
  let some [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t] := args.mapM parseRat
    | throw "Supply two upper triangles of ten rational entries each, in order 00 01 02 03 11 12 13 22 23 33."
  return (⟨a,b,c,d,e,f,g,h,i,j⟩,⟨k,l,m,n,o,p,q,r,s,t⟩)

private def readPair (v : Json) : Except String Pair4 := do
  let fields ← v.getArr?
  let flat ← match fields.toList with
    | [.arr a,.arr b] => do
      unless a.size == 10 && b.size == 10 do throw "Use ten entries for each upper triangle."
      pure (a ++ b)
    | _ => pure fields
  parsePair (← flat.toList.mapM fun x ↦ match x with
    | .str s => pure s
    | _ => x.getInt?.map toString)

private def detCoefficients (P : Pair4) : List String :=
  let f := Probe.detInput P.1 P.2
  [f.a,f.b,f.c,f.d,f.e].map toString

private def widths (P : Pair4) : ℕ × ℕ :=
  (FiniteHilbert.SymSq.Minors.measure (Probe.quadratic P.1 P.2),
   FiniteHilbert.SymSq.Minors.measure (Probe.cubic P.1 P.2))

private def report (P : Pair4) : Json :=
  let (A,B) := P
  let r := widths P
  let header := [("kind",toJson "quaternary-pencil"),
    ("outputRank",toJson (Probe.outputRank A B)),("determinant",toJson (detCoefficients P)),
    ("width2",toJson r.1),("width3",toJson r.2),
    ("quadraticRank",if r.1 == 1 then toJson (Probe.quadraticRank A B) else Json.null),
    ("hessianRank",if r.2 == 1 then toJson (Probe.cubicRank A B) else Json.null)]
  match Probe.answer A B with
  | none => Json.mkObj <| header ++ [("label",Json.null)]
  | some z =>
    let key := ("label",toJson (name z.label))
    Json.mkObj <| header ++ [key,
      ("denominator",toJson (Probe.denominator A B)),
      ("outputTable",tableJson z.output.sparse key),("relationTable",tableJson z.relation.sparse key),
      ("canonical",row false z.label)]

private def reportText (P : Pair4) : String :=
  let (A,B) := P
  match Probe.answer A B with
  | none => s!"Output rank {Probe.outputRank A B}. A pencil of rank two is required."
  | some z =>
    let r := widths P
    let q := if r.1 == 1 then s!"    quadratic rank {Probe.quadraticRank A B}" else ""
    let c := if r.2 == 1 then s!"    Hessian rank {Probe.cubicRank A B}" else ""
    String.intercalate "\n" ([
      s!"Class {name z.label}    targets {names (data z.label).targets}",
      s!"Determinant in binomial coordinates    {String.intercalate " " (detCoefficients P)}",
      s!"Widths    2-minors {r.1}    3-minors {r.2}" ++ q ++ c,
      s!"Input multiplied by {Probe.denominator A B}. Products commute. Unlisted radical products vanish.",
      "H = (1,4,2)    e0 through e5"] ++ productLines z.output.sparse ++
      ["H = (1,4,8)    e0 through e11"] ++ productLines z.relation.sparse ++
      ["", "Canonical representative", modelText z.label])

def showPair (args : List String) (asJson : Bool) : IO Unit := do
  match parsePair args with
  | .error e => throw <| IO.userError e
  | .ok p => IO.println (if asJson then (report p).compress else reportText p)

private def labelOf (p : Pair4) : Except String Label := do
  let some l := Probe.classify p.1 p.2 | throw "Both pairs must have output rank two."
  return l

private def operand (v : Json) : Except String Label := do
  match v with
  | .str s => parse s
  | _ => labelOf (← readPair v)

private def comparison (s t : Label) : Json :=
  let f := Probe.compareLabels s t
  let g := Probe.compareLabels t s
  Json.mkObj [("source",toJson (name s)),("target",toJson (name t)),
    ("isomorphic",toJson f.same),("strict",toJson f.below),("cover",toJson f.edge),
    ("reverseStrict",toJson g.below),("reverseCover",toJson g.edge)]

private def comparisonText (s t : Label) : String :=
  let f := Probe.compareLabels s t
  let g := Probe.compareLabels t s
  if f.same then s!"{name s} and {name t} are isomorphic."
  else if f.edge then s!"{name s} -> {name t} is a cover."
  else if f.below then s!"{name s} degenerates to {name t} through intermediate classes."
  else if g.edge then s!"{name t} -> {name s} is a cover."
  else if g.below then s!"{name t} degenerates to {name s} through intermediate classes."
  else s!"{name s} and {name t} are incomparable."

private def twoOperands (args : List String) : Except String (Label × Label) := do
  if let [a,b] := args then return (← parse a, ← parse b)
  unless args.length == 40 do throw "Use two labels or two pencils with twenty entries each."
  return (← labelOf (← parsePair (args.take 20)), ← labelOf (← parsePair (args.drop 20)))

def compareTwo (args : List String) (asJson : Bool) : IO Unit := do
  match twoOperands args with
  | .error e => throw <| IO.userError e
  | .ok (a,b) => IO.println (if asJson then (comparison a b).compress else comparisonText a b)

private def readReport (compare : Bool) (line : String) : Except String Json := do
  let v ← Json.parse line
  if compare then
    let [s,t] := (← v.getArr?).toList | throw "Supply two labels or pencils."
    return comparison (← operand s) (← operand t)
  return report (← readPair v)

def pairBatch (compare : Bool) : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let out := match readReport compare line with
      | .error msg => Json.mkObj [("error",toJson msg)]
      | .ok x => x
    IO.println out.compress

end QuaternaryQuery

namespace TailQuery
open FiniteHilbert.LongScalar

structure Query where
  d : ℕ
  e : ℕ
  source : Vertex
  target : Option Vertex

private def vertex (roots : Bool) (d : ℕ) (xs : List String) : Except String Vertex := do
  let some ys := xs.mapM parseRat
    | throw "Use integers or fractions n/m with positive denominator."
  if roots then
    if d-2 < ys.length then throw "Use at most d-2 roots, counting repetitions."
    return inspect d (entries (fromRoots ys))
  if ys.isEmpty || d-2+1 < ys.length then
    throw "Supply one to d-1 ordinary coefficients, starting with the constant term."
  return inspect d (entries ys)

private def parse (roots : Bool) (d e : ℕ) (args : List (List String)) : Except String Query := do
  unless 2 ≤ d && d < e do throw "Long scalar tails require 2 ≤ d < e."
  match args with
  | [xs] => return ⟨d,e,← vertex roots d xs,none⟩
  | [xs,ys] => return ⟨d,e,← vertex roots d xs,some (← vertex roots d ys)⟩
  | _ => throw "Supply one list or two lists to compare."

private def parseLine (roots : Bool) (line : String) : Except String Query := do
  let d :: e :: lists := (← (← Json.parse line).getArr?).toList
    | throw "Use [d,e,[values]] or [d,e,[values],[values]]."
  parse roots (← d.getNat?) (← e.getNat?) (← lists.mapM BinaryQuery.readList)

private def label : FiniteHilbert.LongScalar.Tag → String
  | .zero => "O"
  | .power j => s!"B{j}"
  | .many _ => "A"

private def counts (v : Vertex) : List (ℕ × ℕ) :=
  (List.range v.data.degree).filterMap fun i ↦
    let k := FiniteHilbert.Dense.blocks v.data.layers (i+1)
    if k == 0 then none else some (i+1,k)

private def tableFor (q : Query) (v : Vertex) :=
  tableReport q.d q.e (entries v.coeffs)

private def projective (d : ℕ) (v : Vertex) : Option String :=
  if d == 5 then (Five.onVertex v).map fun t ↦ t.elim "infinity" toString else none

private def vertexJson (q : Query) (tables : Bool) (v : Vertex) : Json :=
  let T := v.data.tag
  let children := T.neighbours.map label
  let mult := (counts v).map fun (j,k) ↦ Json.mkObj [("multiplicity",toJson j),("count",toJson k)]
  let extra := if tables then
      let t := tableFor q v
      [("multiplier",toJson t.factor),("scaled",toJson t.scaled),
       ("table",tableJson t.table ("label",toJson (label T)))]
    else []
  Json.mkObj <| [
    ("kind",toJson (label T)),("parameter",toJson (projective q.d v)),
    ("canonical",toJson (v.coeffs.map toString)),
    ("degree",if v.data.zero then Json.null else toJson v.data.degree),
    ("distinct",if v.data.zero then Json.null else toJson v.data.distinct),
    ("blocks",toJson mult),("level",toJson T.level),("maximal",toJson (T.maximal q.d)),
    ("presentation",toJson (T.dimension q.d q.e)),("law",toJson (T.lawDimension q.d q.e)),
    ("incoming",(T.incoming q.d).elim (toJson "continuum") toJson),
    ("sourceDimension",toJson (T.sourceDimension q.d)),
    ("outgoing",toJson children.length),("targets",toJson children)] ++ extra

private def json (q : Query) (tables : Bool) : Json :=
  Json.mkObj <| [
    ("d",toJson q.d),("e",toJson q.e),("hilbert",toJson (hilbert q.d q.e)),
    ("classes",(total q.d).elim (toJson "continuum") toJson),("modality",toJson (q.d-4)),
    ("source",vertexJson q tables q.source)] ++
    match q.target with
    | none => []
    | some v =>
      let a := answer q.source v
      [("target",vertexJson q tables v),("same",toJson a.sameClass),
       ("forward",toJson a.forward),("backward",toJson a.backward),
       ("arrow",toJson a.arrow),("reverseArrow",toJson a.reverseArrow)]

private def vertexText (q : Query) (tables : Bool) (name : String) (v : Vertex) : List String :=
  let T := v.data.tag
  let sizes := (counts v).map fun (j,k) ↦ s!"{k} of size {j}"
  let roots := if v.data.zero then "zero polynomial" else if sizes.isEmpty then "constant"
    else s!"degree {v.data.degree}    roots " ++ String.intercalate ", " sizes
  let lower := T.neighbours.map label
  let inc := (T.incoming q.d).elim "continuum" toString
  let dim := (T.sourceDimension q.d).elim "" fun k ↦ s!"    source dimension {k}"
  let children := if lower.isEmpty then "none" else String.intercalate ", " lower
  let family := (projective q.d v).elim "" fun t ↦ s!"    t = {t}"
  let lines := [
    s!"{name}    {label T}    {roots}{family}",
    s!"  Canonical coefficients {v.coeffs}",
    s!"  Presentation {T.dimension q.d q.e}    law {T.lawDimension q.d q.e}    maximal {T.maximal q.d}",
    s!"  Incoming {inc}{dim}    covers {children}"]
  if tables then
    let t := tableFor q v
    lines ++ [s!"  Multiplier {t.factor}    scaled rows {t.scaled}",
      s!"  Radical basis e0 through e{t.table.rank-1}. Products commute. Unlisted products vanish."] ++
      productLines t.table
  else lines

private def text (q : Query) (tables : Bool) : String :=
  let count := (total q.d).elim "continuum" toString
  let title := s!"H = {hilbert q.d q.e}    classes {count}    modality {q.d-4}"
  let lines := title :: vertexText q tables "Source" q.source
  String.intercalate "\n" <| lines ++ match q.target with
    | none => []
    | some v =>
      let a := answer q.source v
      let status :=
        if a.sameClass then "Isomorphic"
        else if a.arrow then "Source covers target"
        else if a.reverseArrow then "Target covers source"
        else if a.forward then "Source specializes to target through an intermediate class"
        else if a.backward then "Target specializes to source through an intermediate class"
        else "Incomparable"
      vertexText q tables "Target" v ++ [status]

def showOne (roots tables asJson : Bool) (args : List String) : IO Unit := do
  let d :: e :: values := args | throw (IO.userError "Supply d and e before the list.")
  let (some d,some e) := (d.toNat?,e.toNat?) | throw (IO.userError "Use integers 2 ≤ d < e.")
  match parse roots d e (values.splitOn "--to") with
  | .error msg => throw (IO.userError msg)
  | .ok q => IO.println (if asJson then (json q tables).compress else text q tables)

def batch (roots tables : Bool) : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let out := match parseLine roots line with
      | .error msg => Json.mkObj [("error",toJson msg)]
      | .ok q => json q tables
    IO.println out.compress

end TailQuery

namespace CommonQuery
open FiniteHilbert.SourceQuery

private def query (tail strict : Bool) (args : List Nat) : Except String FiniteHilbert.SourceQuery.Result := do
  let d :: js := args | throw (if tail then "Supply the polynomial degree bound n."
    else "Supply the binary degree d.")
  if !tail && d < 2 then throw "A terminal binary diagram requires d ≥ 2."
  let some r :=
      if tail then (if strict then scalarExact? d js else scalar? d js)
      else if strict then binaryExact? d js else binary? d js
    | throw (if tail then "Each scalar label must satisfy 1 ≤ j ≤ n."
      else "Each binary label must satisfy 1 ≤ j ≤ ⌊d/2⌋.")
  return r

private def json : FiniteHilbert.SourceQuery.Result → Json
  | .empty => Json.mkObj [("kind",toJson "empty"),("classes",toJson 0),("dimension",.null)]
  | .finite t => Json.mkObj [("kind",toJson "finite"),("classes",toJson t),("dimension",toJson 0)]
  | .infinite r => Json.mkObj [("kind",toJson "continuum"),("classes",.null),("dimension",toJson r)]

private def text (strict : Bool) (result : FiniteHilbert.SourceQuery.Result) : String :=
  let title := if strict then "Sources with exactly these targets" else "Common sources"
  match result with
  | .empty => if strict then "No sources with exactly these targets." else "No common sources."
  | .finite t => s!"{title} {t}    dimension 0"
  | .infinite r => s!"{title} continuum    dimension {r}"

def showOne (tail strict asJson : Bool) (xs : List String) : IO Unit := do
  let some args := xs.mapM String.toNat? | throw (IO.userError "Use nonnegative integers.")
  match query tail strict args with
  | .error msg => throw (IO.userError msg)
  | .ok r => IO.println (if asJson then (json r).compress else text strict r)

def batch (tail strict : Bool) : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let out := match Json.parse line >>= fromJson? >>= query tail strict with
      | .error msg => Json.mkObj [("error",toJson msg)]
      | .ok r => json r
    IO.println out.compress

end CommonQuery

namespace OrderQuery

open FiniteHilbert.Symmetry

private def groupJson (h : List Nat) : Json :=
  match report? h with
  | none => Json.null
  | some a => Json.mkObj [("orderAutomorphisms",toJson a.count),("generators",toJson a.swaps)]

def symmetries (xs : List String) (json : Bool) : IO Unit := do
  let some h := xs.mapM String.toNat? | throw <| IO.userError "Use nonnegative coefficients."
  if json then return ← IO.println (groupJson h).compress
  let some a := report? h
    | return ← IO.println "Symmetry counts require a nonempty finite stratum."
  IO.println s!"Order automorphisms   {a.count}"
  if a.swaps.isEmpty then return ← IO.println "Every class is fixed."
  IO.println "Each line exchanges all its pairs simultaneously."
  for g in a.swaps do
    IO.println <| String.intercalate "    " (g.map fun (x,y) ↦ x ++ " ↔ " ++ y)

def symmetryBatch : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    match Json.parse line >>= (fromJson? (α := List Nat)) with
    | .ok h => IO.println (groupJson h).compress
    | .error msg => throw <| IO.userError msg

private def isoJson (h k : List Nat) : Json :=
  match both? h k with
  | none => Json.null
  | some (n,m) => Json.mkObj [("order",toJson n),("withDimensions",toJson m)]

def pair (xs : List String) : IO (List Nat × List Nat) := do
  let [a,b] := xs.splitOn "--to"
    | throw <| IO.userError "Supply two Hilbert functions separated by --to."
  let some h := a.mapM String.toNat? | throw <| IO.userError "Use nonnegative coefficients."
  let some k := b.mapM String.toNat? | throw <| IO.userError "Use nonnegative coefficients."
  if h.isEmpty || k.isEmpty then
    throw <| IO.userError "Supply two nonempty coefficient lists."
  return (h,k)

def isoCounts (xs : List String) (json : Bool) : IO Unit := do
  let (h,k) ← pair xs
  if json then return ← IO.println (isoJson h k).compress
  let some (n,m) := both? h k
    | return ← IO.println "Comparison requires two nonempty finite strata."
  IO.println s!"Order isomorphisms   {n}"
  IO.println s!"Preserving dimensions   {m}"

def compareOne (xs : List String) : IO Unit := do
  let (h,k) ← pair xs
  match sameOrder? h k with
  | some true => IO.println "The two finite specialization orders are isomorphic."
  | some false => IO.println "The two finite specialization orders are nonisomorphic."
  | none => IO.println "Comparison requires two nonempty finite strata."

def batch (numbers : Bool) : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    match Json.parse line >>= (fromJson? (α := List (List Nat))) with
    | .ok [h,k] => IO.println (if numbers then isoJson h k else toJson (sameOrder? h k)).compress
    | .ok _ => throw <| IO.userError "Supply a pair of coefficient lists per line."
    | .error msg => throw <| IO.userError msg

def counts (xs : List String) : IO Unit := do
  let some ns := xs.mapM String.toNat? | throw <| IO.userError "Use nonnegative integer lengths."
  if ns.isEmpty then throw <| IO.userError "Supply at least one length."
  IO.println "length,orders"
  for l in ns do
    IO.println s!"{l},{FiniteHilbert.OrderShape.count l}"

private def record : FiniteHilbert.Inverse.Solution → Json
  | .full n e => Json.mkObj [("full",toJson [n,e])]
  | .runs p => Json.mkObj
    [("start",toJson p.start), ("twos",toJson p.twos), ("ones",toJson p.ones)]

private def render : FiniteHilbert.Inverse.Solution → String
  | .full n e => s!"full truncation with {n} generators through degree {e}"
  | .runs p => patternText p

private def invert : List Nat → Except String (List FiniteHilbert.Inverse.Solution)
  | [l,v,e] => .ok (FiniteHilbert.Inverse.solve l v e)
  | _ => .error "Supply length, number of vertices and number of covers."

def inverse (xs : List String) (json : Bool) : IO Unit := do
  let some ns := xs.mapM String.toNat? | throw <| IO.userError "Use nonnegative integers."
  match invert ns with
  | .error msg => throw <| IO.userError msg
  | .ok fs =>
    if json then IO.println (toJson (fs.map record)).compress
    else
      IO.println s!"Matching finite-type Hilbert functions: {fs.length}"
      for f in fs do IO.println (render f)

def inverses : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    match Json.parse line >>= (fromJson? (α := List Nat)) >>= invert with
    | .ok fs => IO.println (toJson (fs.map record)).compress
    | .error msg => throw <| IO.userError msg

private abbrev Recognized := Option FiniteHilbert.Recognition.Answer

private def readMeasurements (count labels : String) (xs : List Nat) :
    Except String Recognized := do
  let q : Kind ← match count with
    | "classes" => pure .classes
    | "covers" => pure .covers
    | _ => throw "Choose classes or covers."
  let z : FiniteHilbert.Recognition.Labels ← match labels with
    | "aut" => pure .lengthAut
    | "orbit" => pure .lengthOrbit
    | "both" => pure .dimensions
    | _ => throw "Choose aut, orbit or both."
  let [x,y,w] := xs
    | throw "Use length, count, dimension for aut or orbit. Use count, orbit, aut for both."
  return FiniteHilbert.Recognition.recover q z (x,y,w)

private def recognizedJson : Recognized → Json
  | none => Json.null
  | some a => Json.mkObj [("solution",record a.solution), ("length",toJson (a.d+1)),
      ("classes",toJson a.counts.1), ("covers",toJson a.counts.2),
      ("orbit",toJson (a.d^2-(a.d+a.k))), ("automorphisms",toJson (a.d+a.k))]

def recognize (xs : List String) (json : Bool) : IO Unit := do
  let c :: z :: rest := xs
    | throw <| IO.userError "Choose classes or covers, then aut, orbit or both."
  let some ns := rest.mapM String.toNat? | throw <| IO.userError "Use nonnegative integers."
  match readMeasurements c z ns with
  | .error msg => throw <| IO.userError msg
  | .ok answer =>
    if json then IO.println (recognizedJson answer).compress
    else match answer with
      | none => IO.println "No matching finite-type Hilbert function."
      | some a =>
        IO.println (render a.solution)
        IO.println s!"Length {a.d+1}   classes {a.counts.1}   covers {a.counts.2}"
        IO.println s!"Closed class   law orbit {a.d^2-(a.d+a.k)}   automorphisms {a.d+a.k}"

private def readMeasurementLine (j : Json) : Except String Recognized := do
  let c :: z :: ns := (← j.getArr?).toList
    | throw "Supply a count selector, a label selector and three numbers."
  readMeasurements (← c.getStr?) (← z.getStr?) (← ns.mapM Json.getNat?)

def recognizeBatch : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let result := match Json.parse line >>= readMeasurementLine with
      | .ok a => recognizedJson a
      | .error msg => Json.mkObj [("error",toJson msg)]
    IO.println result.compress

def symmetryCounts (xs : List String) : IO Unit := do
  let some ns := xs.mapM String.toNat? | throw <| IO.userError "Use nonnegative integer lengths."
  if ns.isEmpty then throw <| IO.userError "Supply at least one length."
  IO.println "length,functions,orders,rigid,two,eight,onOrders,onFunctions,matchedPairs,isomorphisms"
  for l in ns do
    let t := FiniteHilbert.Symmetry.byLength l
    IO.println <| String.intercalate "," <|
      [l,t.functions,t.orders,t.rigid,t.two,t.eight,t.onOrders,t.onFunctions,
        t.matchedPairs,t.isomorphisms].map toString

def recovery (xs : List String) : IO Unit := do
  let some ns := xs.mapM String.toNat? | throw <| IO.userError "Use nonnegative integer lengths."
  if ns.isEmpty then throw <| IO.userError "Supply at least one length."
  IO.println "length,orders,ambiguous,recoverable"
  for l in ns do
    IO.println <| String.intercalate "," <|
      [l, FiniteHilbert.OrderShape.count l, FiniteHilbert.Inverse.ambiguousCount l,
        FiniteHilbert.Inverse.recoverableCount l].map toString

end OrderQuery

namespace TerminalQuery
open FiniteHilbert.Terminal.Query

private def run (expanded : Bool) (a : List ℕ) : Except String Report := do
  if expanded then
    let some r := FiniteHilbert.Terminal.Query.read a
      | throw "Use a full monomial prefix (1,n,...) through degree d-1 and a positive terminal entry at degree d ≥ 2."
    return r
  let [n,d,q] := a
    | throw "Use n d q for embedding dimension, last degree and last entry."
  let some r := ask n d q
    | throw "Require n ≥ 1, d ≥ 2 and 1 ≤ q ≤ binomial(n+d-1,d)."
  return r

private def json (r : Report) : Json :=
  let (v,e) := match r.counts with
    | some (v,e) => (toJson v,toJson e)
    | none => (toJson "continuum",toJson "continuum")
  Json.mkObj [
    ("n",toJson r.letters),("d",toJson r.degree),("q",toJson r.outputs),
    ("r",toJson r.relations),("length",toJson r.length),
    ("modality",toJson r.modality),("classes",v),("covers",e),
    ("maxPresentation",toJson r.presentation),("maxLaw",toJson r.law),
    ("minAut",toJson r.automorphisms)]

private def text (r : Report) : String :=
  let (v,e) := match r.counts with
    | some (v,e) => (toString v,toString e)
    | none => ("continuum","continuum")
  String.intercalate "\n" [
    s!"n = {r.letters}    d = {r.degree}    q = {r.outputs}    r = {r.relations}    length {r.length}",
    s!"Modality {r.modality}    classes {v}    covers {e}",
    s!"Maximum presentation orbit {r.presentation}    maximum law orbit {r.law}",
    s!"Minimum automorphism dimension {r.automorphisms}"]

def showOne (expanded asJson : Bool) (xs : List String) : IO Unit := do
  let some a := xs.mapM String.toNat? | throw <| IO.userError "Use nonnegative integers."
  match run expanded a with
  | .error msg => throw <| IO.userError msg
  | .ok r => IO.println (if asJson then (json r).compress else text r)

def batch (expanded : Bool) : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let input : Except String Report := do
      let a ← (← (← Json.parse line).getArr?).toList.mapM Json.getNat?
      run expanded a
    let out := match input with
      | .error msg => Json.mkObj [("error",toJson msg)]
      | .ok r => json r
    IO.println out.compress

end TerminalQuery

namespace RegularQuery
open FiniteHilbert.Segre.Collision

private def run (a : List ℕ) : Except String RegCommand := do
  let some c := readRegular a
    | throw "Use n for a simple spectrum or n m for a cyclic pair, with n ≥ 2 and 0 < m < n."
  return c

private def json (diagram : Bool) (c : RegCommand) : Json :=
  let (v,e) := c.counts
  let source := match c with
    | .simple _ _ => "simple"
    | .cyclic _ _ _ _ => "cyclic"
  Json.mkObj <| [
    ("n",toJson c.size),("source",toJson source),("top",toJson c.top.write),
    ("regularClasses",toJson v),("regularCovers",toJson e)] ++
    if diagram then [("adjacency",toJson c.rows)] else []

private def label : WrittenKey → String
  | [] => "S"
  | [l] => s!"U{l}"
  | ls => "V(" ++ String.intercalate ", " (ls.map toString) ++ ")"

private def showText (diagram : Bool) (c : RegCommand) : IO Unit := do
  let (v,e) := c.counts
  let title := match c with
    | .simple n _ => s!"Simple spectrum in size {n}"
    | .cyclic n m _ _ => s!"Cyclic pair in size {n} with weights {m} and {n-m}"
  IO.println s!"{title}    source {label c.top.write}"
  IO.println s!"Regular classes {v}    regular covers {e}"
  if diagram then
    for (a,bs) in c.rows do
      let out := if bs.isEmpty then "∅" else String.intercalate "  " (bs.map label)
      IO.println s!"{label a} → {out}"

def showOne (diagram asJson : Bool) (xs : List String) : IO Unit := do
  let some a := xs.mapM String.toNat? | throw <| IO.userError "Use nonnegative integers."
  match run a with
  | .error msg => throw <| IO.userError msg
  | .ok c =>
    if asJson then IO.println (json diagram c).compress
    else showText diagram c

def batch (diagram : Bool) : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let input : Except String RegCommand := do
      let a ← (← (← Json.parse line).getArr?).toList.mapM Json.getNat?
      run a
    let out := match input with
      | .error msg => Json.mkObj [("error",toJson msg)]
      | .ok c => json diagram c
    IO.println out.compress

end RegularQuery

namespace RankQuery
open FiniteHilbert.Segre.Kronecker

private def parse (residual : Bool) (xs : List ℕ) : Except String RankRequest := do
  let some a := readRank residual xs
    | throw (if residual then "Use n b r and optionally m." else "Use n b and optionally m.")
  return a

private def graphFields (a : RankRequest) : List (String × Json) :=
  match a.diagram with
  | none => [("covers",Json.null),("adjacency",Json.null)]
  | some (c,rankAdj) => [("covers",toJson c),("adjacency",toJson rankAdj)]

private def json (diagram : Bool) (a : RankRequest) : Json :=
  Json.mkObj <| [
    ("n",toJson a.n),("rank",toJson a.b),("residual",toJson a.residual),
    ("active",toJson a.active)] ++ (if diagram then graphFields a else []) ++
    match a.output with
    | .empty => [("kind",toJson "empty"),("classes",toJson 0),("dimension",Json.null)]
    | .finite w => [("kind",toJson "finite"),("classes",toJson w),("dimension",toJson 0)]
    | .continuum t => [("kind",toJson "continuum"),("classes",Json.null),("dimension",toJson t)]

private def showText (diagram : Bool) (a : RankRequest) : IO Unit := do
  let r := a.residual.elim "" fun j ↦ s!"    residual size {j}"
  let m := a.active.elim "" fun j ↦ s!"    active dimension {j}"
  IO.println s!"(1,{a.n},2)    normal rank {a.b}{r}{m}"
  match a.output with
  | .empty => IO.println "No classes"
  | .finite w => IO.println s!"Classes {w}    dimension 0"
  | .continuum t => IO.println s!"Continuum many classes    dimension {t}"

  if diagram then
    if let some (c,rankAdj) := a.diagram then
      IO.println s!"Covers {c}"
      for (source,targets) in rankAdj do
        let out := if targets.isEmpty then "∅" else String.intercalate "  " targets
        IO.println s!"{source} → {out}"

def showOne (residual diagram asJson : Bool) (xs : List String) : IO Unit := do
  let some ns := xs.mapM String.toNat? | throw <| IO.userError "Use nonnegative integers."
  match parse residual ns with
  | .error msg => throw <| IO.userError msg
  | .ok a =>
    if asJson then IO.println (json diagram a).compress
    else showText diagram a

def batch (residual diagram : Bool) : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let input : Except String RankRequest := do
      let ns ← (← (← Json.parse line).getArr?).toList.mapM Json.getNat?
      parse residual ns
    let out := match input with
      | .error msg => Json.mkObj [("error",toJson msg)]
      | .ok a => json diagram a
    IO.println out.compress

end RankQuery

def main (args : List String) : IO Unit := do
  if args == ["--rank-diagram-jsonl"] then return ← RankQuery.batch false true
  if let "--rank-diagram" :: xs := args then return ← RankQuery.showOne false true false xs
  if let "--rank-diagram-json" :: xs := args then return ← RankQuery.showOne false true true xs
  for (flag,residual) in [("--rank-count",false),("--residual-count",true)] do
    if args == [flag ++ "-jsonl"] then return ← RankQuery.batch residual false
    if let opt :: xs := args then
      if opt == flag then return ← RankQuery.showOne residual false false xs
      if opt == flag ++ "-json" then return ← RankQuery.showOne residual false true xs
  for (flag,diagram) in [("--regular-count",false),("--regular-diagram",true)] do
    if args == [flag ++ "-jsonl"] then return ← RegularQuery.batch diagram
    if let opt :: xs := args then
      if opt == flag then return ← RegularQuery.showOne diagram false xs
      if opt == flag ++ "-json" then return ← RegularQuery.showOne diagram true xs
  for s in [QuarticQuery.sampleTest .functional, QuarticQuery.sampleTest .relation,
      PencilQuery.sampleTest, PlaneQuery.sampleTest, QuaternaryQuery.sampleTest false,
      QuaternaryQuery.sampleTest true] do
    let flag := "--" ++ s.kind ++ "-test"
    if args == [flag ++ "-jsonl"] then return ← s.tests
    if let opt :: xs := args then
      if opt == flag then return ← s.showTest xs false
      if opt == flag ++ "-json" then return ← s.showTest xs true
  if args == ["--quaternary-model-jsonl"] then return ← QuaternaryQuery.batch
  if let "--quaternary-model" :: xs := args then return ← QuaternaryQuery.showOne xs false
  if let "--quaternary-model-json" :: xs := args then return ← QuaternaryQuery.showOne xs true
  if args == ["--quaternary-pencil-jsonl"] then return ← QuaternaryQuery.pairBatch false
  if let "--quaternary-pencil" :: xs := args then return ← QuaternaryQuery.showPair xs false
  if let "--quaternary-pencil-json" :: xs := args then return ← QuaternaryQuery.showPair xs true
  if args == ["--quaternary-compare-jsonl"] then return ← QuaternaryQuery.pairBatch true
  if let "--quaternary-compare" :: xs := args then return ← QuaternaryQuery.compareTwo xs false
  if let "--quaternary-compare-json" :: xs := args then return ← QuaternaryQuery.compareTwo xs true
  if args == ["--plane-cubic-jsonl"] then return ← PlaneQuery.batch
  if let "--plane-cubic" :: xs := args then return ← PlaneQuery.showOne xs false
  if let "--plane-cubic-json" :: xs := args then return ← PlaneQuery.showOne xs true
  if args == ["--cubic-pencil-jsonl"] then return ← PencilQuery.batch
  if let "--cubic-pencil" :: xs := args then return ← PencilQuery.showOne xs false
  if let "--cubic-pencil-json" :: xs := args then return ← PencilQuery.showOne xs true
  for (flag,expanded) in [("--terminal",false),("--terminal-h",true)] do
    if args == [flag ++ "-jsonl"] then return ← TerminalQuery.batch expanded
    if let opt :: xs := args then
      if opt == flag then return ← TerminalQuery.showOne expanded false xs
      if opt == flag ++ "-json" then return ← TerminalQuery.showOne expanded true xs
  if let "--recognize" :: xs := args then return ← OrderQuery.recognize xs false
  if let "--recognize-json" :: xs := args then return ← OrderQuery.recognize xs true
  if args == ["--recognize-jsonl"] then return ← OrderQuery.recognizeBatch
  if let "--symmetry-count" :: xs := args then return ← OrderQuery.symmetryCounts xs
  if let "--recovery" :: xs := args then return ← OrderQuery.recovery xs
  if let "--inverse" :: xs := args then return ← OrderQuery.inverse xs false
  if let "--inverse-json" :: xs := args then return ← OrderQuery.inverse xs true
  if args == ["--inverse-jsonl"] then return ← OrderQuery.inverses
  if let "--order-count" :: xs := args then return ← OrderQuery.counts xs
  if let "--symmetries" :: xs := args then return ← OrderQuery.symmetries xs false
  if let "--symmetries-json" :: xs := args then return ← OrderQuery.symmetries xs true
  if args == ["--symmetries-jsonl"] then return ← OrderQuery.symmetryBatch
  if let "--isomorphisms" :: xs := args then return ← OrderQuery.isoCounts xs false
  if let "--isomorphisms-json" :: xs := args then return ← OrderQuery.isoCounts xs true
  if args == ["--isomorphisms-jsonl"] then return ← OrderQuery.batch true
  if args == ["--same-order-jsonl"] then return ← OrderQuery.batch false
  if let "--same-order" :: xs := args then return ← OrderQuery.compareOne xs
  for (flag,tail,strict) in [("--binary-sources",false,false),("--tail-sources",true,false),
      ("--binary-exact",false,true),("--tail-exact",true,true)] do
    if args == [flag ++ "-jsonl"] then return ← CommonQuery.batch tail strict
    if let opt :: xs := args then
      if opt == flag then return ← CommonQuery.showOne tail strict false xs
      if opt == flag ++ "-json" then return ← CommonQuery.showOne tail strict true xs
  for (flag,monic,tables) in [("--form-model",false,false),("--monic-model",true,false),
      ("--form-model-tables",false,true),("--monic-model-tables",true,true)] do
    if args == [flag ++ "-jsonl"] then return ← FormQuery.models monic tables
    if let opt :: xs := args then
      if opt == flag then return ← FormQuery.showModel monic tables false xs
      if opt == flag ++ "-json" then return ← FormQuery.showModel monic tables true xs
  for (flag,monic,key) in [("--form",false,false),("--monic",true,false),
      ("--form-key",false,true),("--monic-key",true,true)] do
    if args == [flag ++ "-jsonl"] then return ← FormQuery.batch monic key
    if let opt :: xs := args then
      if opt == flag then return ← FormQuery.showOne monic key false xs
      if opt == flag ++ "-json" then return ← FormQuery.showOne monic key true xs
  for (flag,byRoots,tables) in [("--tail",false,false),("--tail-roots",true,false),
      ("--tail-tables",false,true),("--tail-roots-tables",true,true)] do
    if args == [flag ++ "-jsonl"] then return ← TailQuery.batch byRoots tables
    if let opt :: xs := args then
      if opt == flag then return ← TailQuery.showOne byRoots tables false xs
      if opt == flag ++ "-json" then return ← TailQuery.showOne byRoots tables true xs
  if args == ["--binary-jsonl"] then return ← BinaryQuery.batch
  if let "--binary" :: xs := args then return ← BinaryQuery.showOne xs false
  if let "--binary-json" :: xs := args then return ← BinaryQuery.showOne xs true
  for mode in [BinaryQuery.TablesMode.split, .monic, .form] do
    let flag := "--" ++ mode.kind
    if args == [flag ++ "-jsonl"] then return ← BinaryQuery.tablesBatch mode
    if let opt :: xs := args then
      if opt == flag then return ← BinaryQuery.showTables mode xs false
      if opt == flag ++ "-json" then return ← BinaryQuery.showTables mode xs true
  for s in [QuarticQuery.Side.functional, .relation] do
    let flag := "--" ++ s.kind
    if args == [flag ++ "-jsonl"] then return ← QuarticQuery.batch s
    if let opt :: xs := args then
      if opt == flag then return ← QuarticQuery.showOne s xs false
      if opt == flag ++ "-json" then return ← QuarticQuery.showOne s xs true
  if let "--maxima" :: ns := args then return ← showMaxima ns false
  if let "--maxima-json" :: ns := args then return ← showMaxima ns true
  if let "--length" :: ns := args then
    let some lengths := ns.mapM String.toNat?
      | throw <| IO.userError "Use nonnegative integer lengths."
    if lengths.isEmpty then
      throw <| IO.userError "Usage: lake env lean --run Checks/Hasse.lean --length 6 7 8"
    IO.println "length,finite,one,atMostOne,classes,covers,components"
    for l in lengths do
      let t := byLength l
      IO.println (String.intercalate "," ([l,t.finite,t.one,t.atMostOne,t.classes,
        t.covers,t.components].map toString))
    return
  if args == ["--chain-profile-jsonl"] || args == ["--tables-jsonl"] || args == ["--closed-tables-jsonl"] ||
      args == ["--closed-profile-jsonl"] || args == ["--sharp-count-jsonl"] || args == ["--summary-jsonl"] ||
      args == ["--jsonl"] || args == ["--closed-jsonl"] || args == ["--closed-count-jsonl"] ||
      args == ["--closed-dimensions-jsonl"] || args == ["--dimensions-jsonl"] then
    let stdin ← IO.getStdin
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      match Json.parse line >>= (fromJson? (α := List Nat)) with
      | .ok h =>
        if args == ["--tables-jsonl"] then IO.println (tablesJson h).compress
        else if args == ["--closed-tables-jsonl"] then IO.println (closedTablesJson h).compress
        else if args == ["--chain-profile-jsonl"] then IO.println (chainJson h).compress
        else if args == ["--closed-profile-jsonl"] then IO.println (toJson (closedProfile h)).compress
        else if args == ["--sharp-count-jsonl"] then IO.println (sharpCount h)
        else if args == ["--summary-jsonl"] then IO.println (summaryJson h).compress
        else if args == ["--dimensions-jsonl"] then IO.println (diagramJson h).compress
        else if args == ["--closed-count-jsonl"] then IO.println (closedCount h)
        else if args == ["--closed-dimensions-jsonl"] then
          IO.println (toJson ((closedDimensions h).map dimensionJson)).compress
        else if args == ["--closed-jsonl"] then IO.println (closedJson h).compress
        else IO.println (asJson h (solve h)).compress
      | .error msg => throw <| IO.userError msg
    return
  let (mode,args) := match args with
    | "--closed" :: hs => (1,hs)
    | "--closed-count" :: hs => (2,hs)
    | "--closed-dimensions" :: hs => (3,hs)
    | "--dimensions" :: hs => (4,hs)
    | "--summary" :: hs => (5,hs)
    | "--sharp-count" :: hs => (6,hs)
    | "--closed-profile" :: hs => (7,hs)
    | "--tables" :: hs => (8,hs)
    | "--closed-tables" :: hs => (9,hs)
    | "--chain-profile" :: hs => (10,hs)
    | _ => (0,args)
  if args.isEmpty then
    throw <| IO.userError "Usage: lake env lean --run Checks/Hasse.lean 1 3 2 1"
  let some h := args.mapM String.toNat?
    | throw <| IO.userError "Use nonnegative integer coefficients starting with 1."
  if mode == 1 then
    IO.println (closedText h)
    return
  if mode == 2 then
    IO.println (closedCount h)
    return
  if mode == 3 then
    IO.println (dimensionsText h)
    return
  if mode == 4 then
    IO.println (diagramText h)
    return
  if mode == 5 then
    IO.println (summaryText h)
    return
  if mode == 6 then
    IO.println (sharpCount h)
    return
  if mode == 7 then
    IO.println (profileText h)
    return
  if mode == 8 || mode == 9 then
    IO.println (tableText h (mode == 9))
    return
  if mode == 10 then
    IO.println (chainText h)
    return
  IO.println (solve h).describe
  if let some c := chains? h then
    IO.println s!"Maximal chain lengths {c.lengths}   ranked {c.ranked}"
