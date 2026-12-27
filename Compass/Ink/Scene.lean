import Compass.Construction.Trace
import Ink.Motion
import Compass.Ink.Basic

namespace Compass

variable {K : Type}

private def exactObject (fmt : K → String) : Obj K → String
  | .pt p => s!"({fmt p.x}, {fmt p.y})"
  | .line l => s!"a={fmt l.a}, b={fmt l.b}, c={fmt l.c} (ax + by = c)"
  | .circle c => s!"center=({fmt c.center.x}, {fmt c.center.y}), r²={fmt c.r2}"

variable [Field K] [Ink.Projection K] {prog : List Step} {givens out : List (Obj K)}

/-- A checked history. Branch flags describe the program, not a choice of real embedding. -/
def runScene (fmt : K → String) (_h : Realizes prog givens out) : Ink.Scene K Nat :=
  let drawing := Ink.figure (out.zipIdx.map fun (o,i) =>
    let d := (Ink.draw o).ref i
    if i < givens.length then d.layer "givens"
    else match o with
      | .pt _ => d.blue.layer "results"
      | _ => (d.gray.width 1).layer "construction")
  let base := out.zipIdx.foldl (fun scene (o,i) =>
    let s := scene.property i "Exact" (exactObject fmt o)
    if i < givens.length then s.describe i s!"Given {i}" else s) drawing.scene
  (prog.zipIdx givens.length).foldl (fun s (step,i) =>
    (s.describe i (reprStr step)).dependsOn i step.inputs.eraseDups) base

/-- Exact prefix scenes, with no interpolation between mathematical steps. -/
def runTimeline (fmt : K → String) (h : Realizes prog givens out) (seconds : ℚ := 1) :
    Ink.Timeline (Ink.Scene K Nat) :=
  let frame := fun (n : Nat) =>
    let caption := match n with
      | 0 => "Givens"
      | i+1 => s!"Step {i+1}: {(prog[i]?.map reprStr).getD ""}"
    Ink.TimedFrame.mk (runScene fmt (h.take n)) seconds caption
  ⟨((List.range (prog.length + 1)).map frame).toArray⟩

/-- A refused instruction appends a diagnostic, not a fictitious object. -/
def traceTimeline [DecidableEq K] {O : SqrtOracle K} (fmt : K → String)
    (t : RunTrace O prog givens)
    (explain : Ink.Scene K Nat → Ink.Scene K Nat := id) (seconds : ℚ := 1) :
    Ink.Timeline (Ink.Scene K Nat) :=
  let replay := runTimeline fmt t.realizes seconds
  match t.rest with
  | [] => replay
  | step :: _ =>
    let s := runScene fmt t.realizes
    let msg := s!"Refused at step {t.done.length + 1}: {reprStr step}"
    let s := step.inputs.eraseDups.foldl (fun a i => a.property i "This evaluation" msg) s
    let last := explain {s with drawing := s.drawing.highlight step.inputs}
    ⟨replay.frames.push ⟨last,seconds,msg⟩⟩

/-- Optional inspector view of the same timeline. -/
def inspectTimeline (t : Ink.Timeline (Ink.Scene K Nat)) : Ink.Panels Nat :=
  (Ink.Panels.mk (t.frames.toList.map fun f => (f.caption,f.value.projected)) true true).shared

end Compass
