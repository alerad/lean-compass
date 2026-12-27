import Compass.Ink.Clock

/-! One panel per instrument. All geometry and captions are baked in Lean. -/
open Compass.Motion Move

def arrows (w : Journey) : String :=
  String.ofList (w.map fun m => if m = go then '→' else '←')

def samples := 10

def axis (z : ℤ) : String :=
  let p : ℤ → Ink.Point ℚ := fun x => ⟨x,0⟩
  let ticks := Ink.figure ((List.range 15).map fun k =>
    let x := (k : ℤ) - 7
    (Ink.draw (p x)).label (toString x))
  let f := Ink.segment (p (-7)) (p 7) + ticks + (Ink.draw (p z)).red.width 5
  Ink.toSvg (f.window (-8,-1) (8,1)) {size := 500, paper := none, ink := "#153f40"}

def scene (name : String) (sizes : List Nat) (w : Journey) (note : String := "")
    (line := false) : Lean.Json :=
  let stops := List.range (w.length+1)
  let trace := fun n => stops.map fun k => (run (dial n) (w.take k) 0).val
  let frames := (List.range (w.length*samples+1)).map fun f =>
    -- At a boundary show the completed swing, before moving the needle.
    let k := (f - 1) / samples
    let j := f - k*samples
    let t := Ink.Time.clamp (((j : ℚ) - 2) / (samples - 2))
    let m := w[k]?.getD go
    let panels :=
      sizes.map fun n => film n (run (dial n) (w.take k) 0) m t
    let done := f / samples
    let z := label (w.take done)
    let caption := if line then s!"Displacement: {z}" else if 0 < t.val ∧ t.val < 1 then
      "Compass swing · fixed radius" else
      String.intercalate "   /   " (sizes.map fun n =>
        let idx := (run (dial n) (w.take done) 0).val
        s!"Cycle {n+1} · state {idx}")
    (panels, if line then axis z else "", caption)
  Lean.Json.mkObj [
    ("name", Lean.toJson name), ("word", Lean.toJson (arrows w)), ("note", Lean.toJson note),
    ("dials", Lean.toJson (sizes.map fun n => (n+1, trace n))),
    ("frames", Lean.toJson frames), ("stride", Lean.toJson samples),
    ("labels", Lean.toJson (stops.map fun k => label (w.take k)))]

private def instruction (k : Nat) : String :=
  if k < 10 then
    let left := if k % 5 < 2 then "A" else if k < 5 then "the right endpoint" else "O"
    let side := if k % 2 == 0 then "above" else "below"
    let width := if k < 5 then "5/4" else "5/8"
    if k % 5 == 4 then
      if k < 5 then "Join the crossings to locate B on the rim."
      else "Bisect AO: the crossings determine M."
    else s!"Centre {left} · opening {width} radius · mark {side}"
  else if k == 10 then "Set the opening to MB."
  else if k == 11 then "Pivot at M from B to the right radius."
  else if k == 12 then "Keep the pencil at P. Move the needle to B."
  else s!"Chord {k-12} of 5 · BP fixed · central angle 72°"

def draft (name note : String) (first count : Nat) : Lean.Json :=
  let stride := 16
  let frames := (List.range (count*stride+1)).map fun i =>
    let j := (i-1)/stride
    let k := first+j
    let t := Ink.Time.clamp ((((i-j*stride : Nat) : ℚ)-2) / 12)
    let fig := if k < 13 then Draft.prepare k t else Draft.walk (k-13) t
    ([plate fig], "", instruction k)
  Lean.Json.mkObj [("name", .str name), ("word", .str ""), ("note", .str note),
    ("beats", Lean.toJson count), ("frames", Lean.toJson frames), ("stride", Lean.toJson stride),
    ("dials", .arr #[]), ("labels", Lean.toJson [0])]

def main : IO Unit := do
  let lap := List.replicate 5 go
  let compareTrips := fun (u v : Journey) =>
    let w := u ++ undo v
    let r := reduce w
    [scene "Compare" [4] w s!"{arrows u} versus {arrows v} · run u v⁻¹",
     scene "Reduction" [4] r "Reduced word on the original cycle",
     scene "Finite test" [r.length] r s!"Reduced length {r.length} · cycle length {r.length+1}"]
  let product := fun (a b : Journey) =>
    scene (arrows a ++ " × " ++ arrows b) [7] (substitute a b) "→ denotes v and ← denotes its inverse in the outer word."
  let pages := [
    [draft "Construction" "Bisect the diameter, then the left radius. The red segment shows the opening." 0 18,
     draft "Chord BP" "First set MB. After marking P, reset the compass to BP." 10 3,
     draft "Pentagon" "Each gold mark intersects the rim. The fifth returns to B." 13 5,
     scene "Two steps" [4] [go,go], scene "Round trip" [4] [go,go,back,back]],
    [scene "Inverse steps" [4,3] [go,back], scene "Five forward" [4,3] lap],
    [scene "Five stops" [4] lap, scene "Six stops" [5] lap],
    [scene "Triangle + square" [2,3] (List.replicate 12 go),
     scene "Square + hexagon" [3,5] (List.replicate 12 go)],
    [scene "Compare" [4] (lap ++ undo [go,back]) "u = →→→→→, v = →←",
     scene "Reduction" [4] (reduce (lap ++ undo [go,back])) "The reduced word completes one circuit."],
    compareTrips [go,back,back,back,back,back,back] [back,go],
    [product [back,back] [back,back,back], product [back,back] [go,go,go]],
    [scene "Concatenation" [4] ([go,go] ++ [back,back,back]) "Two forward, then three back" true,
     scene "Substitution" [4] (substitute [back,back] [back,back,back]) "Two copies of the inverse of ←←←" true]]
  IO.println (Lean.toJson pages).compress
