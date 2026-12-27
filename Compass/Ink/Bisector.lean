import Compass.Construction.Builder
import Compass.Construction.Restricted
import Compass.Classics.Midpoint
import Compass.Fields.Sqrt
import Compass.Ink.Instruments

/-! A 3–4–5 triangle on each side of the bisector keeps all strokes rational.
The gauge supplies the opening; the four strokes restrict two construction circles. -/
namespace Compass.Bisector

def A : Point ℚ := ⟨-3,0⟩
def B : Point ℚ := ⟨3,0⟩
def gauge : Point ℚ := ⟨-3,5⟩
def givens : List (Obj ℚ) := [.pt A, .pt B, .pt gauge]

def program := Build.compile givens.length do
  let l ← Build.compass ⟨0⟩ ⟨0⟩ ⟨2⟩
  let r ← Build.compass ⟨1⟩ ⟨0⟩ ⟨2⟩
  let p ← Build.meetCC l r .direct
  let q ← Build.meetCC l r .negated
  let bisector ← Build.line p q
  let base ← Build.line ⟨0⟩ ⟨1⟩
  Build.meetLL bisector base

def leftCircle := Circle.compass A A gauge
def rightCircle := Circle.compass B A gauge
def upperLeft : Ink.CircularArc ℚ := ⟨leftCircle, ⟨1,3⟩, ⟨-8/5,24/5⟩, .counterclockwise⟩
def upperRight : Ink.CircularArc ℚ := ⟨rightCircle, ⟨-1,3⟩, ⟨8/5,24/5⟩, .clockwise⟩
def lowerLeft : Ink.CircularArc ℚ := ⟨leftCircle, ⟨1,-3⟩, ⟨-8/5,-24/5⟩, .clockwise⟩
def lowerRight : Ink.CircularArc ℚ := ⟨rightCircle, ⟨-1,-3⟩, ⟨8/5,-24/5⟩, .counterclockwise⟩

def P : Point ℚ := ⟨0,4⟩
def Q : Point ℚ := ⟨0,-4⟩
def ruler : StraightedgePose ℚ := ⟨P,Q⟩
def M := meetLL ruler.line (Line.through A B)

theorem valid : upperLeft.Valid ∧ upperRight.Valid ∧ lowerLeft.Valid ∧ lowerRight.Valid := by
  decide +kernel

theorem crossings : arcCrossings upperLeft upperRight 48 = [P] ∧
    arcCrossings lowerLeft lowerRight 48 = [Q] := by decide +kernel

/-- Each pair singles out its intended point, independently of the oracle sign. -/
theorem unique (x : Point ℚ) :
    (upperLeft.On x ∧ upperRight.On x ↔ x = P) ∧
    (lowerLeft.On x ∧ lowerRight.On x ↔ x = Q) := by
  have hn : (radAxis leftCircle rightCircle).norm2 ≠ 0 := by decide +kernel
  have hr : 48 ^ 2 = discCC leftCircle rightCircle := by decide +kernel
  constructor
  · rw [← mem_arcCrossings_iff (a := upperLeft) (b := upperRight) hn hr,
        crossings.1, List.mem_singleton]
  · rw [← mem_arcCrossings_iff (a := lowerLeft) (b := lowerRight) hn hr,
        crossings.2, List.mem_singleton]

theorem guided : ruler.guides ruler.pencil :=
  ruler.guides_pencil (by decide +kernel)

def output := givens ++ [.circle leftCircle, .circle rightCircle, .pt P, .pt Q,
  .line ruler.line, .line (Line.through A B), .pt M]

theorem runs : Realizes program givens output :=
  eval_sound ratSqrt (by decide +kernel)

theorem correct : output[9]? = some (.pt M) ∧ IsMidpoint A B M ∧
    (P.x - Q.x) * (B.x - A.x) + (P.y - Q.y) * (B.y - A.y) = 0 := by
  unfold IsMidpoint
  decide +kernel

open Ink.Storyboard

/-- Require valid endpoints before taking a swing. References are output positions. -/
private def swing (i : Nat) (a : Ink.CircularArc ℚ) (_ : a.Valid) : Ink.Storyboard Nat :=
  drawOver 1 (swingArc i a)

def story : Ink.Storyboard Nat := do
  let base := ((Ink.segment A B).gray.refs [0,1]) +
    ((Ink.draw A).label "A").ref 0 + ((Ink.draw B).label "B").ref 1
  caption "Set the opening to AG = 5"
  showFigure (base + ((Ink.draw gauge).label "G").ref 2 +
    (Ink.draw (CompassPose.mk A gauge)).refs [0,2])
  wait 1
  showFigure base
  caption "Cross above AB"
  swing 3 upperLeft valid.1
  swing 4 upperRight valid.2.1
  appear (((Ink.draw P).label "P").ref 5)
  caption "Keep the opening and cross below AB"
  swing 4 lowerRight valid.2.2.2
  swing 3 lowerLeft valid.2.2.1
  appear (((Ink.draw Q).label "Q").ref 6)
  caption "Rule PQ"
  drawOver 1 (ruleSegment 7 ruler)
  caption "M bisects AB"
  appear (((Ink.draw M).red.label "M").ref 9)
  wait 2

end Compass.Bisector
