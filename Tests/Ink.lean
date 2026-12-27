import Compass.Ink

namespace Compass.InkTests

def A : Point ℚ := ⟨0, 0⟩
def P : Point ℚ := ⟨1, 1⟩
def C := Circle.through A P

#draw C
#draw (Line.through A P)
#draw ((Ink.draw C).blue + (Ink.draw P).red.label "P")

-- The squared radius is rational even though the radius isn't.
example : C.r2 = 2 := by decide +kernel
example : C.On P := Circle.on_through A P
#guard (Ink.toSvg C).contains "<path"

def run := eval Pent.oracle pentProg pentGivens
#guard run.map List.length == some 18
def original := drawRun (run.getD [])
def twin := original.mapScalars Pent.tau

#guard original.references == List.range 18
#guard (Ink.Camera.compile original.scene 256).items.length == 18
#guard (Ink.Camera.compile twin.scene 256).items.length == 18
example : twin = drawRun ((run.getD []).map (Obj.map Pent.tau)) :=
  drawRun_map Pent.tau _
example : twin.references = original.references := by simp [twin]

#explore (original.beside twin).linked

end Compass.InkTests

namespace Compass.InkTests

example (xs : List (Obj F)) : (drawRun xs).references = List.range xs.length :=
  drawRun_references xs

#guard pentagonScene.related 8 == [3,6]
#guard pentagonScene.related 17 == [7,16]
#guard pentagramScene.edges == pentagonScene.edges
#guard pentagonScene.drawing.references.take 18 == List.range 18
#guard pentagonScene.drawing.references.drop 18 == [3,9,9,11,11,13,13,15,15,17]
#guard getPt pentOutput 3 == getPt pentOutput 17
#guard getPt pentOutput 9 == some V1
#guard getPt (pentOutput.map (Obj.map Pent.tau)) 9 == some V3
#guard twinPanels.link && (twinPanels.items.map (·.2.bounds)).eraseDups.length == 1
#guard pentReplay.frames.size == 15
#guard (pentReplay.frames.toList.take 1).all fun f =>
  let s := f.value
  s.drawing.references == [0,1,2,3] && s.edges.isEmpty
#guard triangleTrace.rest == [.meetCC 2 3 true]
#guard triangleReplay.frames.toList.map (·.value.drawing.references.length) == [2,3,4,4]
#guard (triangleReplay.frames.toList.drop 3).any fun f =>
  let s := f.value
  s.declarations.contains (2,``euclidI1_impossible)

-- Independent vector adapter; local indices must not alias construction indices.
structure Velocity where
  dx : ℚ
  dy : ℚ

instance : Ink.ToFigure ℚ Velocity where
  toFigure v := Ink.segment ⟨0,0⟩ ⟨v.dx,v.dy⟩

def combined : Ink.Figure ℚ (Sum Nat Nat) :=
  (drawRun [.pt A,.circle C]).mapRefs Sum.inl +
    ((Ink.draw (Velocity.mk 1 0)).ref 0).mapRefs Sum.inr

#guard combined.references == [.inl 0,.inl 1,.inr 0]
#guard (combined.only [.inr 0]).marks.length == 1

end Compass.InkTests

namespace Compass.InkTests

example : Ink.Timeline (Ink.Scene F Nat) := pentReplay
example : Ink.Animation.sweepCircle C P .counterclockwise Ink.Time.finish = Ink.draw C :=
  Ink.Animation.sweepCircle_finish C P _

example : CompassSwing (circleMotion C P .clockwise) C.center C.r2 :=
  circleMotion_swing C P .clockwise (Circle.on_through A P)

example : ¬ ∃ o, StepOK triangleTrace.objects (.meetCC 2 3 true) o :=
  triangleTrace.no_next_of_complete Pent.oracle_complete (ss := []) (by decide +kernel)

#guard (Ink.Animation.prepare pentReplay
  {playback := .once, camera := .fixed ((-3,-3),(3,3))}).isOk
#guard (Ink.Animation.prepare triangleReplay {}).isOk

end Compass.InkTests

namespace Compass.Bisector

example : CompassSwing (arcMotion upperLeft) A 25 := by
  have h : upperLeft.circle.r2 = 25 := by decide +kernel
  rw [← h]
  exact arcMotion_swing upperLeft valid.1

example (t : Ink.Time) : lowerRight.On (arcMotion lowerRight t).pencil :=
  arcMotion_on lowerRight valid.2.2.2 t

example : arcCrossings upperLeft upperRight (-48) = [P] := by decide +kernel
example : arcCrossings upperLeft lowerRight 48 = [] := by decide +kernel

-- A double root must not produce a duplicate mark.
example : arcCrossings
    (⟨⟨⟨-1,0⟩,1⟩, ⟨-1,-1⟩, ⟨-1,1⟩, .counterclockwise⟩ : Ink.CircularArc ℚ)
    ⟨⟨⟨1,0⟩,1⟩, ⟨1,1⟩, ⟨1,-1⟩, .counterclockwise⟩ 0 = [⟨0,0⟩] := by
  decide +kernel

#guard (Ink.Animation.prepare story {fps := 4, camera := .fixed ((-6,-6),(6,6))}).isOk

end Compass.Bisector
