import Ink.Animation.Arc
import Ink.Figure.Render
import Compass.Instruments
import Ink.Animation.Story

namespace Compass
variable {K : Type}

instance : Ink.ToFigure K (CompassPose K) where
  toFigure c := (Ink.segment c.needle c.pencil).gray + Ink.draw c.needle + (Ink.draw c.pencil).red

instance : Ink.ToFigure K (StraightedgePose K) where
  toFigure r := ((Ink.segment r.a r.b).gray.width 6).opacity (1/2)

variable [Field K]

/-- Use the same pencil trajectory as Ink's sweepArc. -/
def arcMotion (a : Ink.CircularArc K) : Ink.Animation (CompassPose K) :=
  fun t => ⟨a.circle.center, Ink.Animation.followArc a t⟩

theorem arcMotion_swing (a : Ink.CircularArc K) (h : a.Valid) :
    CompassSwing (arcMotion a) a.circle.center a.circle.r2 :=
  ⟨fun _ => rfl, Ink.Animation.followArc_on_circle a h⟩

def circleMotion (c : Circle K) (p : Point K) (dir := Ink.Direction.counterclockwise) :
    Ink.Animation (CompassPose K) :=
  fun t => ⟨c.center, Ink.Animation.followCircle c p dir t⟩

theorem circleMotion_swing (c : Circle K) (p : Point K) (dir : Ink.Direction) (h : c.On p) :
    CompassSwing (circleMotion c p dir) c.center c.r2 :=
  ⟨fun _ => rfl, Ink.Animation.followCircle_on_circle c p dir h⟩

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem arcMotion_on (a : Ink.CircularArc K) (h : a.Valid) (t : Ink.Time) :
    a.On (arcMotion a t).pencil :=
  Ink.Animation.followArc_on a h t

theorem arcMotion_locus_subset (a : Ink.CircularArc K) (h : a.Valid) :
    pencilLocus (arcMotion a) ⊆ a.support :=
  Set.iUnion_subset fun t => Set.singleton_subset_iff.mpr (arcMotion_on a h t)

/-- Lift the instrument at the end so a storyboard retains only the stroke. -/
private def withTool (stroke tool : Ink.Figure ℚ) (i : Nat) (t : Ink.Time) : Ink.Figure ℚ Nat :=
  let d := ((stroke.blue.width 2).ref i).layer "strokes"
  if t.val = 1 then d else d + (tool.ref i).layer "instrument"

def swingArc (i : Nat) (a : Ink.CircularArc ℚ) : Ink.Animation (Ink.Figure ℚ Nat) :=
  fun t => withTool (Ink.Animation.sweepArc a t) (Ink.draw (arcMotion a t)) i t

/-- Keep only ink left on the page, excluding the moving instrument. -/
def strokesOnly (d : Ink.Figure ℚ Nat) : Ink.Figure ℚ Nat :=
  ⟨d.marks.filter fun m => m.layer == "strokes"⟩

theorem swingArc_stroke_support (i : Nat) (a : Ink.CircularArc ℚ) (t : Ink.Time) :
    (strokesOnly (swingArc i a t)).support = (Ink.Animation.sweepArc a t).support := by
  unfold swingArc withTool
  dsimp only
  split <;> rfl

/-- The union of the stroke layers of a compass swing is exactly the chosen arc. -/
theorem sweptSupport_swingArc (i : Nat) (a : Ink.CircularArc ℚ) (h : a.Valid) :
    ((swingArc i a).map strokesOnly).sweptSupport = (Ink.draw a).support := by
  rw [← Ink.Animation.sweptSupport_sweepArc a h]
  exact congrArg Set.iUnion (funext (swingArc_stroke_support i a))

def swingCircle (i : Nat) (c : Circle ℚ) (p : Point ℚ)
    (dir := Ink.Direction.counterclockwise) : Ink.Animation (Ink.Figure ℚ Nat) :=
  fun t => withTool (Ink.Animation.sweepCircle c p dir t) (Ink.draw (circleMotion c p dir t)) i t

def StraightedgePose.pencil (r : StraightedgePose ℚ) : Ink.Animation (Point ℚ) :=
  fun t => r.a.lerp r.b t.val

theorem StraightedgePose.guides_pencil (r : StraightedgePose ℚ) (h : r.a ≠ r.b) :
    r.guides r.pencil := by
  refine ⟨h, fun t => ?_⟩
  simp only [line, pencil, Ink.Line.On, Ink.Line.through, Ink.Point.lerp]
  ring

def ruleSegment (i : Nat) (r : StraightedgePose ℚ) : Ink.Animation (Ink.Figure ℚ Nat) :=
  fun t => withTool (Ink.Animation.grow r.a r.b t)
    (Ink.draw r + (Ink.draw (r.pencil t)).red) i t

end Compass
