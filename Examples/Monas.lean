import Compass.Ink
import Mathlib.Analysis.Real.Sqrt

/-! John Dee, Monas Hieroglyphica (1564), Theorem XXIII.
AB is one unit. The coordinate frame and choices of half-circle are editorial.
The optional ornamental strokes are omitted. -/
namespace Examples.Monas
open Ink Compass

def A : Point ℚ := ⟨0,0⟩
def B : Point ℚ := ⟨0,1⟩
def C : Point ℚ := ⟨0,-3⟩
def D : Point ℚ := ⟨-2,0⟩
def E : Point ℚ := ⟨2,0⟩
def I : Point ℚ := ⟨0,3⟩
def R : Point ℚ := ⟨0,5⟩
def K : Point ℚ := ⟨0,6⟩
def F : Point ℚ := ⟨-2,6⟩
def P : Point ℚ := ⟨2,6⟩
def M : Point ℚ := ⟨-1,-3⟩
def N : Point ℚ := ⟨1,-3⟩
def O : Point ℚ := ⟨-2,-3⟩
def Q : Point ℚ := ⟨2,-3⟩

def solarCircle := Circle.through I B
def lunarCircle := Circle.through K F
def lunarArc : CircularArc ℚ := ⟨lunarCircle,F,P,.counterclockwise⟩
def leftHorn : CircularArc ℚ := ⟨Circle.through M C,C,O,.counterclockwise⟩
def rightHorn : CircularArc ℚ := ⟨Circle.through N C,C,Q,.clockwise⟩

/-! ## Executing the measurements

The third given fixes the positive horizontal direction. Use a 3–4–5
triangle to rule each auxiliary diameter without leaving ℚ. -/
def givens : List (Obj ℚ) := [.pt A, .pt B, .pt ⟨1,0⟩]

private def diameter (centre other a b c r : PointRef) (side : RootBranch) : Build LineRef := do
  let four ← Build.compass centre c b
  let five ← Build.compass other a r
  Build.line (← Build.meetCC four five side) centre

def program := Build.compile givens.length do
  let a : PointRef := ⟨0⟩
  let b : PointRef := ⟨1⟩
  let axis ← Build.line a b
  let base ← Build.line a ⟨2⟩
  let two ← Build.meetLC axis (← Build.circle b a) .direct
  let span ← Build.circle a two
  let d ← Build.meetLC base span .negated
  let _e ← Build.meetLC base span .direct
  let i ← Build.meetLC axis (← Build.compass b a d) .direct
  let c ← Build.meetLC axis (← Build.circle a i) .negated
  let r ← Build.meetLC axis (← Build.circle i b) .direct
  let k ← Build.meetLC axis (← Build.compass r a b) .direct
  let top ← diameter k i a b c r .negated
  let moon ← Build.compass k a d
  let _f ← Build.meetLC top moon .negated
  let _p ← Build.meetLC top moon .direct
  let bottom ← diameter c a a b c r .direct
  let unit ← Build.compass c a b
  let m ← Build.meetLC bottom unit .negated
  let n ← Build.meetLC bottom unit .direct
  let _o ← Build.meetLC bottom (← Build.circle m c) .negated
  Build.meetLC bottom (← Build.circle n c) .direct

private theorem success : (eval ratSqrt program givens).isSome := by decide +kernel
def output := (eval ratSqrt program givens).get success

theorem monas_runs : Realizes program givens output :=
  eval_sound ratSqrt (Option.eq_some_of_isSome success)

theorem named_points :
    [0,1,13,8,9,11,15,17,23,24,30,31,33,35].filterMap (getPt output) =
    [A,B,C,D,E,I,R,K,F,P,M,N,O,Q] := by decide +kernel

theorem supporting_circles :
    [14,22,32,34].filterMap (getCircle output) =
    [solarCircle,lunarCircle,leftHorn.circle,rightHorn.circle] := by decide +kernel

/-! ## The cross and the nine-part axis -/
theorem unit_length : dist2 A B = 1 := by decide +kernel
theorem cross_proportions :
    dist2 A B = 1 ∧ dist2 A C = 9 ∧ dist2 A D = 4 ∧ dist2 A E = 4 := by decide +kernel
theorem cross_equal : dist2 C B = dist2 D E := by decide +kernel
theorem cross_perpendicular :
    (B.x-C.x)*(E.x-D.x) + (B.y-C.y)*(E.y-D.y) = 0 := by decide +kernel
theorem horizontal_bisected : A = Compass.Point.mid D E := by decide +kernel
theorem vertical_not_bisected : A ≠ Compass.Point.mid C B := by decide +kernel
theorem nine_parts : dist2 C K = 9^2 * dist2 A B := by decide +kernel
theorem transfers : dist2 B I = dist2 A D ∧ dist2 R K = dist2 A B ∧
    dist2 K F = dist2 A D := by decide +kernel

theorem solar_diameter : solarCircle.On B ∧ solarCircle.On R ∧
    I = Compass.Point.mid B R := by decide +kernel
theorem principal_radii : solarCircle.r2 = 4 * dist2 A B ∧
    lunarCircle.r2 = 4 * dist2 A B := by decide +kernel
theorem equal_radii : solarCircle.r2 = lunarCircle.r2 := by decide +kernel
theorem horn_radii : leftHorn.circle.r2 = dist2 A B ∧
    rightHorn.circle.r2 = dist2 A B := by decide +kernel
theorem arcs_valid : lunarArc.Valid ∧ leftHorn.Valid ∧ rightHorn.Valid := by decide +kernel
theorem semicircles : K = Compass.Point.mid F P ∧ M = Compass.Point.mid C O ∧
    N = Compass.Point.mid C Q := by decide +kernel
theorem moon_below : lunarArc.On ⟨0,4⟩ ∧ ¬ lunarArc.On ⟨0,8⟩ := by decide +kernel
theorem horns_above : leftHorn.On ⟨-1,-2⟩ ∧ rightHorn.On ⟨1,-2⟩ ∧
    ¬ leftHorn.On ⟨-1,-4⟩ ∧ ¬ rightHorn.On ⟨1,-4⟩ := by decide +kernel

/-! ## One contact and two crossings -/
theorem horn_crossings : arcCrossings leftHorn rightHorn 0 = [C] := by decide +kernel

theorem horns_meet_only_at_C (p : Point ℚ) :
    leftHorn.On p ∧ rightHorn.On p ↔ p = C := by
  have hn : (radAxis leftHorn.circle rightHorn.circle).norm2 ≠ 0 := by decide +kernel
  have hr : (0 : ℚ)^2 = discCC leftHorn.circle rightHorn.circle := by decide +kernel
  rw [← mem_arcCrossings_iff (a := leftHorn) (b := rightHorn) hn hr,
    horn_crossings, List.mem_singleton]

theorem horn_intersection : leftHorn.support ∩ rightHorn.support = {C} := by
  ext p
  exact horns_meet_only_at_C p

theorem horns_meet_real (x y : ℝ) :
    ((x+1)^2 + (y+3)^2 = 1 ∧ (x-1)^2 + (y+3)^2 = 1) ↔ x = 0 ∧ y = -3 := by
  constructor
  · rintro ⟨h,g⟩
    have hx : x = 0 := by nlinarith
    subst x
    exact ⟨rfl, by nlinarith [sq_nonneg (y+3)]⟩
  · rintro ⟨rfl,rfl⟩
    norm_num

theorem principal_discriminant : discCC solarCircle lunarCircle = 63 := by decide +kernel
theorem principal_root_refused : ratSqrt.sqrt? (discCC solarCircle lunarCircle) = none :=
  by decide +kernel

theorem no_rational_intersection :
    ¬ ∃ p : Point ℚ, solarCircle.On p ∧ lunarCircle.On p := by
  rintro ⟨p,h⟩
  have hn : (radAxis solarCircle lunarCircle).norm2 ≠ 0 := by decide +kernel
  obtain ⟨δ,hδ,_⟩ := (on_circle_circle_iff hn p).mp h
  exact (SqrtOracle.eq_none_iff ratSqrt_complete _).mp principal_root_refused ⟨δ,hδ⟩

theorem principal_intersections (x y : ℝ) :
    (x^2 + (y-3)^2 = 4 ∧ x^2 + (y-6)^2 = 4) ↔ y = 9/2 ∧ x^2 = 7/4 := by
  constructor
  · rintro ⟨h,g⟩
    have hy : y = 9/2 := by nlinarith
    subst y
    exact ⟨rfl, by nlinarith⟩
  · rintro ⟨rfl,h⟩
    constructor <;> nlinarith

/-- The two real crossings lie on the actual selected half-circle. -/
theorem real_crossings (x y : ℝ) :
    (solarCircle.map (fun q : ℚ => (q : ℝ))).On ⟨x,y⟩ ∧
    (lunarArc.map (fun q : ℚ => (q : ℝ))).On ⟨x,y⟩ ↔
    y = 9/2 ∧ (x = Real.sqrt 7 / 2 ∨ x = -(Real.sqrt 7 / 2)) := by
  have hs : (Real.sqrt 7 / 2)^2 = 7/4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [← sq_eq_sq_iff_eq_or_eq_neg, hs, ← principal_intersections]
  norm_num [solarCircle, lunarArc, lunarCircle, Circle.through, Circle.map, Point.map,
    CircularArc.map, CircularArc.On, Direction.accepts, orient, Circle.On, dist2, I,B,K,F,P]
  intro h g
  nlinarith

/-! ## The visible strokes and their symmetry -/
def elements := Ink.segment C B + Ink.segment D E
def sun := draw solarCircle + draw I
def moon := draw lunarArc
def aries := draw leftHorn + draw rightHorn
def monas := elements + sun + moon + aries

theorem reflected_horn : (draw leftHorn).reflectVertical = draw rightHorn := by decide +kernel
theorem reflected_moon : moon.reflectVertical = draw lunarArc.reverse := by decide +kernel
theorem reflected_sun : sun.reflectVertical = sun := by decide +kernel

private theorem segment_reverse (a b : Point ℚ) :
    (Ink.segment a b).support = (Ink.segment b a).support := by
  have sub (p q : Point ℚ) : p.lerp q '' Set.Icc 0 1 ⊆ q.lerp p '' Set.Icc 0 1 := by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨1-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    ext <;> simp [Ink.Point.lerp] <;> ring
  simpa [Ink.segment, mark, Figure.support, Figure.geometry, Geometry.support] using
    Set.Subset.antisymm (sub a b) (sub b a)

theorem moon_symmetric : moon.reflectVertical.support = moon.support := by
  rw [reflected_moon]
  change (Figure.arc lunarArc.reverse).support = (Figure.arc lunarArc).support
  simpa [Figure.arc, mark, Figure.support, Figure.geometry, Geometry.support] using
    lunarArc.reverse_support

theorem monas_symmetric : monas.reflectVertical.support = monas.support := by
  have h : monas.reflectVertical =
      Ink.segment C B + Ink.segment E D + sun + moon.reflectVertical +
        (draw rightHorn + draw leftHorn) := by decide +kernel
  rw [h]
  unfold monas elements aries
  simp only [Figure.support_add, segment_reverse E D, moon_symmetric,
    Set.union_comm (draw rightHorn).support (draw leftHorn).support]

/-! ## Instruments: these are motion laws, not checks of sampled frames. -/
theorem solar_swing : CompassSwing (circleMotion solarCircle B) I 4 := by
  have hr : solarCircle.r2 = 4 := by decide +kernel
  rw [← hr]
  exact circleMotion_swing solarCircle B .counterclockwise (Circle.on_through I B)
theorem lunar_swing : CompassSwing (arcMotion lunarArc) K 4 := by
  have hr : lunarArc.circle.r2 = 4 := by decide +kernel
  rw [← hr]
  exact arcMotion_swing lunarArc arcs_valid.1
theorem left_swing : CompassSwing (arcMotion leftHorn) M 1 := by
  have hr : leftHorn.circle.r2 = 1 := by decide +kernel
  rw [← hr]
  exact arcMotion_swing leftHorn arcs_valid.2.1
theorem right_swing : CompassSwing (arcMotion rightHorn) N 1 := by
  have hr : rightHorn.circle.r2 = 1 := by decide +kernel
  rw [← hr]
  exact arcMotion_swing rightHorn arcs_valid.2.2
theorem lunar_pencil (t : Ink.Time) : lunarArc.On (arcMotion lunarArc t).pencil :=
  arcMotion_on lunarArc arcs_valid.1 t

def upright : StraightedgePose ℚ := ⟨C,B⟩
def bar : StraightedgePose ℚ := ⟨D,E⟩
theorem upright_guides : upright.guides upright.pencil := upright.guides_pencil (by decide +kernel)
theorem bar_guides : bar.guides bar.pencil := bar.guides_pencil (by decide +kernel)

/-! ## Reading the diagram -/
def guides := (Ink.segment C K + Ink.segment F P + Ink.segment O Q).gray.dashed.width 1

def named (p : Point ℚ) (s : String) := (draw p).label s

def labels := figure [named A "A", named B "B", named C "C", named D "D", named E "E",
  named I "I", named R "R", named K "K", named F "F", named P "P", named M "M",
  named N "N", named O "O", named Q "Q"]

def construction := guides + monas + labels

def measured := monas + (Ink.segment (Point.mk (21/8 : ℚ) (-3)) ⟨21/8,6⟩ +
  figure ((List.range 10).map fun i =>
    let y := (i : ℚ) - 3
    Ink.segment ⟨5/2,y⟩ ⟨11/4,y⟩)).gray.width 1

def assembly := stages [("I. Cross", elements), ("II. Sun", elements + sun),
  ("III. Moon", elements + sun + moon), ("IV. Aries", monas)]

inductive Part | elements | sun | moon | aries | auxiliary
  deriving DecidableEq, BEq, Repr

def annotated : Figure ℚ Part :=
  (guides.ref Part.auxiliary).layer "Construction lines" +
  (elements.ref Part.elements).layer "Cross" +
  (sun.ref Part.sun).layer "Sun" +
  (moon.ref Part.moon).layer "Moon" +
  (aries.ref Part.aries).layer "Aries"

def explorer : Scene ℚ Part :=
  annotated.window (-5,-4) (5,7)
    |>.describe .elements "Equal perpendicular strokes, divided differently at A."
    |>.property .elements "Arm lengths" "1, 3, 2, 2"
    |>.evidence .elements ``cross_equal |>.evidence .elements ``cross_perpendicular
    |>.evidence .elements ``cross_proportions
    |>.describe .sun "Circle through B and R with visible centre I."
    |>.property .sun "Radius" "2 AB"
    |>.evidence .sun ``solar_diameter |>.evidence .sun ``solar_swing
    |>.evidence .sun ``no_rational_intersection
    |>.describe .moon "Lower semicircle about K."
    |>.property .moon "Radius" "2 AB"
    |>.evidence .moon ``moon_below |>.evidence .moon ``lunar_pencil
    |>.evidence .moon ``real_crossings
    |>.describe .aries "Upper semicircles about M and N, meeting at C."
    |>.property .aries "Radius" "AB"
    |>.evidence .aries ``horn_radii |>.evidence .aries ``horn_intersection
    |>.describe .auxiliary "Axis CK and the hidden diameters."
    |>.evidence .auxiliary ``nine_parts |>.evidence .auxiliary ``monas_runs

-- Keep the original references on reflection, so selecting one horn
-- identifies its image rather than the object at its old location.
def reflection :=
  let d := (elements + sun + moon).ref 0 + ((draw leftHorn).blue.ref 1) +
    ((draw rightHorn).red.ref 2)
  (d.beside d.reflectVertical).linked.shared

def detail := ((draw solarCircle).blue + (draw lunarArc).red +
  (Ink.segment (Point.mk (-2 : ℚ) (9/2)) ⟨2,9/2⟩).gray.dashed).window (-3,2) (3,8)

open Ink.Storyboard

def story : Storyboard Nat := do
  let ab := named A "A" + named B "B"
  caption "The common measure: AB = 1"
  showFigure ((ab + (Ink.segment A B).gray).ref 0)
  wait 2
  caption "Extend the upright: AC = 3 AB"
  showFigure ((ab + named C "C").ref 0)
  drawOver 2 (ruleSegment 3 upright)
  caption "Mark two units on either side of A"
  appear ((named D "D" + named E "E").ref 4)
  drawOver 2 (ruleSegment 4 bar)
  caption "Both strokes measure four units"
  showFigure (elements.ref 4)
  wait 1
  caption "Set BI = 2 AB"
  showFigure ((elements + named B "B" + named I "I" + (Ink.segment B I).gray.dashed).ref 11)
  wait 1
  caption "Draw the circle through B about I"
  drawOver 3 (swingCircle 14 solarCircle B)
  caption "The circle meets the axis again at R"
  appear ((named R "R" + (Ink.segment I R).gray.dashed).ref 15)
  wait 1
  caption "Set RK = AB and KF = 2 AB"
  appear ((named K "K" + named F "F" + named P "P" +
    (Ink.segment F P + Ink.segment R K).gray.dashed).ref 21)
  wait 2
  caption "Sweep from F to P below K"
  drawOver 2 (swingArc 22 lunarArc)
  caption "Set CM = CN = AB"
  showFigure (((elements + sun + moon).ref 0) +
    ((named M "M" + named N "N" + named C "C" + (Ink.segment O Q).gray.dashed).ref 28))
  wait 1
  caption "Sweep from C to O about M"
  drawOver 2 (swingArc 32 leftHorn)
  caption "Sweep from C to Q about N"
  drawOver 2 (swingArc 34 rightHorn)
  caption "Remove the guides and retain only the solar centre"
  showFigure ((monas.width 3).ref 0)
  wait 2
  caption "Monas Hieroglyphica · 1564"
  wait 2

def paper : Ink.Style := {size := 480, ink := "#24201c", paper := some "#faf7ef"}
def playback : Ink.Animation.Config :=
  {fps := 12, playback := .once, style := paper, camera := .fixed ((-5,-4),(5,7))}

#draw (s := paper) (monas.width 3)
#draw construction
#draw measured
#draw assembly
#explore explorer
#explore reflection
#explore (runScene toString monas_runs)
#animate story with playback

end Examples.Monas

open Examples.Monas

def main : IO Unit := do
  Ink.writeSvg "docs/assets/monas.svg" (monas.width 3) paper
  Ink.writeSvg "docs/assets/monas-construction.svg" construction paper
  Ink.writeSvg "docs/assets/monas-measured.svg" measured paper
  Ink.writeSvg "docs/assets/monas-assembly.svg" assembly {paper with size := 260}
  Ink.writeSvg "docs/assets/monas-reflection.svg" reflection {paper with size := 300}
  Ink.writeSvg "docs/assets/monas-detail.svg" detail paper
  Ink.writeAnimatedSvg "docs/assets/monas-story.svg" story playback
