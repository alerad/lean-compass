import Compass.Ink.Bisector
import Compass.Ink.Instruments
import Compass.Applications
import Compass.Ink.Projection
import Compass.Ink.Support
import Ink.Widget
import Compass.Ink.Scene

/-! # Explorers for the classics
Open Examples/Explore.lean for the widgets. Evidence links expose declaration
statements; they do not certify that a statement describes a selected mark.
-/

namespace Compass

private theorem goldenSuccess : (eval Q5.oracle goldenCut gGivens).isSome := by decide +kernel

def goldenScene : Ink.Scene Q5 Nat :=
  let s := runScene exactQ5 (eval_sound Q5.oracle (Option.eq_some_of_isSome goldenSuccess))
  let s := (s.evidence 6 ``goldenCut_complete).evidence 7 ``conj_P
  {s with bounds := some ((-2,-2),(2,2))}

private theorem pentSuccess : (eval Pent.oracle pentProg pentGivens).isSome := by decide +kernel

def pentOutput := (eval Pent.oracle pentProg pentGivens).get pentSuccess

theorem pentOutput_realizes : Realizes pentProg pentGivens pentOutput :=
  eval_sound Pent.oracle (Option.eq_some_of_isSome pentSuccess)

/-- Derived chords, not construction steps. Both endpoints remain selectable. -/
private def chords (out : List (Obj F)) : Ink.Figure F Nat :=
  let path := [3,9,11,13,15,17]
  Ink.figure <| (path.zip path.tail).filterMap fun (i,j) => do
    let a ← getPt out i
    let b ← getPt out j
    return (((Ink.segment a b).width 3).refs [i,j]).layer "polygon"

private def decorate {out : List (Obj F)} (h : Realizes pentProg pentGivens out)
    (star : Bool) : Ink.Scene F Nat :=
  let s := runScene exactF h
  let edges := if star then (chords out).purple else (chords out).blue
  let s := {s with drawing := s.drawing.highlight [6] + edges, bounds := some ((-3,-3),(3,3))}
  let s := (s.property 6 "Opening²" (if star then "diagonal: (5 + √5)/2" else "side: (5 − √5)/2"))
    |>.evidence 6 ``tau_side |>.evidence 8 ``tau_side
  let names := if star then ["V3","V1","V4","V2"] else ["V1","V2","V3","V4"]
  let s := ([9,11,13,15].zip names).foldl (fun a (i,v) =>
    (a.property i "Vertex" v).evidence i ``tau_vertices) s
  let s := (s.property 3 "Start" "B").property 17 "Return" "B"
  s.evidence 9 (if star then ``diagonal_eq else ``side_eq)
    |>.evidence 17 (if star then ``pentagram_runs else ``pentProg_runs)
    |>.evidence 17 ``pentProg_twin |>.evidence 17 ``drawRun_map

def pentagonScene := decorate pentOutput_realizes false

/-- Transport the entire environment, not a second evaluation with different flags. -/
def pentagramScene := decorate (pentProg_twin pentOutput_realizes) true

def twinPanels : Ink.Panels Nat :=
  Ink.Panels.mk [("Pentagon",pentagonScene.projected),
    ("Pentagram · τ",pentagramScene.projected)] true false

def pentReplay := runTimeline exactF pentOutput_realizes

def triangleTrace := evalTrace Pent.oracle euclidI1 [.pt ⟨0,0⟩, .pt ⟨1,0⟩]

theorem unit_discriminant :
    discCC (Circle.through (⟨0,0⟩ : Point F) ⟨1,0⟩)
      (Circle.through ⟨1,0⟩ ⟨0,0⟩) = 3 := by decide +kernel

def triangleReplay := traceTimeline exactF triangleTrace fun s =>
  [2,3].foldl (fun a i =>
    a.property i "No realization" "Discriminant 3 has no square root in ℚ(√5)(sin 36°)."
      |>.evidence i ``unit_discriminant |>.evidence i ``Pent.not_sq_three
      |>.evidence i ``Pent.no_equilateral |>.evidence i ``euclidI1_impossible
      |>.evidence i ``Pent.euclidI1_refused) s

end Compass
