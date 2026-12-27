import Compass.Ink
import Compass.MotionComparison

namespace Compass.Motion
open Move

variable {K : Type} [Field K] {n : Nat}

/-- A clock whose two buttons select the two neighboring compass crossings. -/
structure Wheel (K : Type) [Field K] (n : Nat) where
  vertex : Fin (n+1) → Point K
  gauge : K
  distinct : ∀ i j, vertex i = vertex j → i = j
  rim : ∀ i, (Circle.through (⟨0,0⟩ : Point K) (vertex 0)).On (vertex i)
  forward : ∀ i, dist2 (vertex i) (vertex (act (dial n) go i)) = gauge
  backward : ∀ i, dist2 (vertex i) (vertex (act (dial n) back i)) = gauge

def Wheel.arc (d : Wheel K n) (i : Fin (n+1)) (m : Move) : Ink.CircularArc K :=
  ⟨⟨d.vertex i,d.gauge⟩, d.vertex (act (dial n) (flip m) i),
    d.vertex (act (dial n) m i), if m = go then .clockwise else .counterclockwise⟩

theorem Wheel.valid (d : Wheel K n) (i : Fin (n+1)) (m : Move) : (d.arc i m).Valid := by
  cases m
  · exact ⟨d.backward i, d.forward i⟩
  · exact ⟨d.forward i, d.backward i⟩

/-- Any history, either direction: a fixed needle and opening throughout the
swing, finishing on the rim at precisely the next abstract state. -/
theorem Wheel.tick (d : Wheel K n) (w : Journey) (m : Move) :
    let i := run (dial n) w 0
    let p := arcMotion (d.arc i m)
    CompassSwing p (d.vertex i) d.gauge ∧
    (p Ink.Time.finish).pencil = d.vertex (run (dial n) (w ++ [m]) 0) ∧
    (Circle.through ⟨0,0⟩ (d.vertex 0)).On (p Ink.Time.finish).pencil := by
  refine ⟨arcMotion_swing _ (d.valid _ _), ?_, ?_⟩
  · simp only [arcMotion, Ink.Animation.followArc_finish, append]; rfl
  · simp only [arcMotion, Ink.Animation.followArc_finish]; exact d.rim _

/-- Reading actual points neither loses nor invents a clock distinction. -/
theorem Wheel.observe (d : Wheel K n) (u v : Journey) :
    d.vertex (run (dial n) u 0) = d.vertex (run (dial n) v 0) ↔ Same (dial n) u v :=
  ⟨d.distinct _ _, fun h => congrArg d.vertex h⟩

set_option maxHeartbeats 2000000
def pentagon : Wheel F 4 where
  vertex := ![B,V1,V2,V3,V4]
  gauge := dist2 B PF
  distinct := by decide +kernel
  rim := by decide +kernel
  forward := by decide +kernel
  backward := by decide +kernel

theorem from_program : Realizes pentProg pentGivens pentOutput ∧
    [3,9,11,13,15,17].map (getPt pentOutput) =
      (List.range 6).map fun k => some (pentagon.vertex
        (run (dial 4) (List.replicate k go) 0)) := by
  exact ⟨pentOutput_realizes, by decide +kernel⟩

def cut : Ink.CircularArc F :=
  ⟨Circle.through ⟨-1/2,0⟩ B, B, PF, .counterclockwise⟩

theorem opening : cut.Valid ∧ getPt pentOutput 6 = some cut.finish ∧
    pentagon.gauge = dist2 B cut.finish := by decide +kernel

def square : Wheel ℚ 3 where
  vertex := ![⟨0,-1⟩,⟨1,0⟩,⟨0,1⟩,⟨-1,0⟩]
  gauge := 2
  distinct := by decide +kernel
  rim := by decide +kernel
  forward := by decide +kernel
  backward := by decide +kernel

private theorem nonsquare2 : ∀ r : ℚ, r ^ 2 ≠ 2 + 0 * r := by
  intro r h
  have h2 : Irrational (√(2 : ℕ)) := Nat.Prime.irrational_sqrt (by decide)
  apply h2
  refine ⟨|r|, ?_⟩
  rw [zero_mul, add_zero] at h
  have : ((|r| : ℚ) : ℝ) ^ 2 = 2 := by push_cast; rw [sq_abs]; exact_mod_cast h
  push_cast
  rw [← this, Real.sqrt_sq (by positivity)]
  simp

local instance : Fact (∀ r : ℚ, r ^ 2 ≠ 2 + 0 * r) := ⟨nonsquare2⟩

abbrev Root2 := QuadraticAlgebra ℚ 2 0
private theorem nonsquare3 : ∀ r : ℚ, r ^ 2 ≠ 3 + 0 * r := by
  intro r h
  have h3 : Irrational (√(3 : ℕ)) := Nat.Prime.irrational_sqrt (by decide)
  apply h3
  refine ⟨|r|, ?_⟩
  rw [zero_mul, add_zero] at h
  have : ((|r| : ℚ) : ℝ) ^ 2 = 3 := by push_cast; rw [sq_abs]; exact_mod_cast h
  push_cast
  rw [← this, Real.sqrt_sq (by positivity)]
  simp

local instance : Fact (∀ r : ℚ, r ^ 2 ≠ 3 + 0 * r) := ⟨nonsquare3⟩

abbrev Root3 := QuadraticAlgebra ℚ 3 0

def triangle : Wheel Root3 2 where
  vertex := ![⟨0,-1⟩,⟨⟨0,1/2⟩,1/2⟩,⟨⟨0,-1/2⟩,1/2⟩]
  gauge := 3
  distinct := by decide +kernel
  rim := by decide +kernel
  forward := by decide +kernel
  backward := by decide +kernel

def hexagon : Wheel Root3 5 where
  vertex := ![⟨0,-1⟩,⟨⟨0,1/2⟩,-1/2⟩,⟨⟨0,1/2⟩,1/2⟩,⟨0,1⟩,
    ⟨⟨0,-1/2⟩,1/2⟩,⟨⟨0,-1/2⟩,-1/2⟩]
  gauge := 1
  distinct := by decide +kernel
  rim := by decide +kernel
  forward := by decide +kernel
  backward := by decide +kernel

def octagon : Wheel Root2 7 where
  vertex := ![⟨0,-1⟩,⟨⟨0,1/2⟩,⟨0,-1/2⟩⟩,⟨1,0⟩,⟨⟨0,1/2⟩,⟨0,1/2⟩⟩,
    ⟨0,1⟩,⟨⟨0,-1/2⟩,⟨0,1/2⟩⟩,⟨-1,0⟩,⟨⟨0,-1/2⟩,⟨0,-1/2⟩⟩]
  gauge := ⟨2,-1⟩
  distinct := by decide +kernel
  rim := by decide +kernel
  forward := by decide +kernel
  backward := by decide +kernel

local instance : Ink.Projection Root2 := quadProjection (K := ℚ) inferInstance 2 (Ink.Camera.sqrtQ 2)
local instance : Ink.Projection Root3 := quadProjection (K := ℚ) inferInstance 3 (Ink.Camera.sqrtQ 3)

open Ink

private def rust (f : Figure K) := (f.color (.rgb 171 62 31)).width 4
private def gold (f : Figure K) := (f.color (.rgb 174 121 45)).width 3

/-- Partial stroke and the pose use the same pencil trajectory. -/
def stroke (a : CircularArc K) : Animation (Figure K) := fun t =>
  let pose := arcMotion a t
  gold (Animation.sweepArc a t) + rust (draw pose)

def Wheel.frame (d : Wheel K n) (i : Fin (n+1)) (m : Move) :
    Animation (Figure K) := fun t =>
  let o : Point K := ⟨0,0⟩
  let vs := List.ofFn d.vertex
  let a := d.arc i m
  let face := (draw (Circle.through o (d.vertex 0))).gray +
    (Ink.polygon vs).width 2 + points vs + (draw (d.vertex 0)).label "B" + draw o
  let hand := fun p => rust (Ink.segment o p + draw p)
  if t.val = 0 then face + hand (d.vertex i)
  else if t.val = 1 then face + hand a.finish
  else face + (Ink.segment o (d.vertex i)).gray.dashed + stroke a t

def transfer (k : Nat) : CircularArc F :=
  let a := pentagon.arc (run (dial 4) (List.replicate k go) 0) go
  if k = 0 then {a with start := PF} else a

theorem transfer_valid (k : Nat) : (transfer k).Valid := by
  cases k with
  | zero => decide +kernel
  | succ k => exact pentagon.valid _ _

theorem transfer_correct (k : Nat) :
    CompassSwing (arcMotion (transfer k)) (pentagon.vertex
      (run (dial 4) (List.replicate k go) 0)) pentagon.gauge ∧
    (arcMotion (transfer k) Time.finish).pencil =
      pentagon.vertex (run (dial 4) (List.replicate (k+1) go) 0) := by
  have h := transfer_valid k
  have e := arcMotion_swing _ h
  have t := (pentagon.tick (List.replicate k go) go).2.1
  rw [List.replicate_succ']
  cases k with
  | zero => exact ⟨e, by simp only [arcMotion, Animation.followArc_finish]; rfl⟩
  | succ k => exact ⟨e, t⟩

/-- Reveal only the prefix already visited. The two possible intersections
are distinguished by the direction of travel, not by a new opening. -/
def construction (k : Nat) : Animation (Figure F) := fun t =>
  let atStep := fun j => run (dial 4) (List.replicate j go) 0
  let vs := (List.range (k+1)).map fun j => pentagon.vertex (atStep j)
  let a := transfer k
  let base := draw (Circle.through ⟨0,0⟩ B) + (draw B).label "B" +
    (Ink.segment B PF).gray.dashed + (draw PF).label "P" +
    (Figure.polyline vs).width 3 + points vs
  if t.val = 1 then base + gold (draw a) + rust (Ink.segment a.circle.center a.finish + draw a.finish)
  else base + stroke a t

def openingFilm : Animation (Figure F) := fun t =>
  let o : Point F := ⟨0,0⟩
  let base := draw (Circle.through o B) + (Ink.segment ⟨-1,0⟩ ⟨1,0⟩).gray +
    (draw B).label "B" + (draw o).label "O" + (draw cut.circle.center).label "M"
  if t.val = 1 then base + gold (draw cut) + rust (Ink.segment B PF) + (draw PF).label "P"
  else base + stroke cut t

def plate [Projection K] (f : Figure K) : String :=
  toSvg (f.bound (6/5)) { size := 420, paper := none, ink := "#153f40" }

def film (n : Nat) (i : Fin (n+1)) (m : Move) : Animation String :=
  match n, i with
  | 2, j => fun t => plate (Compass.Motion.triangle.frame j m t)
  | 3, j => fun t => plate (square.frame j m t)
  | 4, j => fun t => plate (pentagon.frame j m t)
  | 5, j => fun t => plate (hexagon.frame j m t)
  | 7, j => fun t => plate (octagon.frame j m t)
  | _, _ => fun _ => ""

end Compass.Motion

namespace Compass.Motion
open Ink

/-- Move the needle while keeping the pencil at a reference point. This
adjusts the opening with the pencil lifted, not a constant-radius swing. -/
def adjust {K : Type} [Field K] (p a b : Point K) : Animation (CompassPose K) :=
  fun t => ⟨a.lerp b t.val, p⟩

theorem adjust_ends {K : Type} [Field K] [CharZero K] (p a b : Point K) :
    adjust p a b Time.start = ⟨a,p⟩ ∧ adjust p a b Time.finish = ⟨b,p⟩ := by
  simp [adjust, Time.start, Time.finish, Point.lerp]

namespace Draft
private def o : Point F := ⟨0,0⟩
private def a : Point F := ⟨-1,0⟩
private def e : Point F := ⟨1,0⟩
private def mid := cut.circle.center

/-- Four short strokes, in pairs above and below each segment.
The two scales use similar 3–4–5 triangles. -/
def crossing (small below : Bool) : Point F :=
  let y : F := if small then 3/8 else 3/4
  ⟨if small then -1/2 else 0, if below then -y else y⟩

theorem bisectors (small below : Bool) :
    let x := crossing small below
    let b := if small then o else e
    let m := if small then mid else o
    dist2 a x = dist2 b x ∧
    dist2 a x = (if small then 5/8 else 5/4 : F)^2 ∧
    m.x + m.x = a.x + b.x ∧ m.y + m.y = a.y + b.y ∧
    (Line.through (crossing small false) (crossing small true)).On m := by
  cases small <;> cases below <;> decide +kernel

theorem cross :
    (Line.through (crossing false false) (crossing false true)).On B ∧
    (Circle.through o e).On B ∧
    (e.x-a.x)*(B.x-o.x) + (e.y-a.y)*(B.y-o.y) = 0 := by decide +kernel

/-- A small rational rotation of the pencil about the needle, on either
side of a crossing. The halfway point is the exact landing, not a sample. -/
def near (c p : Point F) (before : Bool) : Point F :=
  let x := p.x-c.x
  let y := p.y-c.y
  let s : F := if before then 24 else -24
  ⟨c.x+(143*x-s*y)/145,c.y+(s*x+143*y)/145⟩

theorem near_radius (c p : Point F) (b : Bool) :
    dist2 c (near c p b) = dist2 c p := by
  cases b <;> simp [near, dist2] <;> ring

def mark (c p : Point F) (second : Bool) : CircularArc F :=
  ⟨Circle.through c p, if second then p else near c p true,
    if second then near c p false else p, .clockwise⟩

theorem mark_swing (c p : Point F) (b : Bool) :
    CompassSwing (arcMotion (mark c p b)) c (dist2 c p) := by
  apply arcMotion_swing (mark c p b)
  cases b <;> simp [CircularArc.Valid, mark, Circle.On, Circle.through, near_radius]

private def tickMark (c p : Point F) : Figure F :=
  draw (mark c p false) + draw (mark c p true)

private def traceMark (c p : Point F) (t : Time) : Figure F :=
  if t.val ≤ 1/2 then stroke (mark c p false) (Time.clamp (2*t.val))
  else gold (draw (mark c p false)) + stroke (mark c p true) (Time.clamp (2*t.val-1))

private def guides (small : Bool) (count : Nat) : Figure F :=
  figure ((List.range count).map fun i =>
    tickMark (if i < 2 then a else if small then o else e) (crossing small (i%2 == 1)))

private def base : Figure F :=
  draw (Circle.through o e) + (Ink.segment a e).gray +
  (draw a).label "A" + (draw o).label "O" + draw e

private def axes : Figure F :=
  base + (guides false 4 + Ink.segment B ⟨0,1⟩).gray + (draw B).label "B"

private def frame : Figure F :=
  axes + (guides true 4 + Ink.segment (crossing true false) (crossing true true)).gray +
    (draw mid).label "M"

def prepare (k : Nat) (t : Time) : Figure F :=
  let small := k ≥ 5
  let right := if small then o else e
  let j := k % 5
  let paper := if small then axes else base
  if k < 10 then
    if j < 4 then
      paper + gold (guides small j) +
        traceMark (if j < 2 then a else right) (crossing small (j%2 == 1)) t
    else
      let top := if small then crossing true false else (⟨0,1⟩ : Point F)
      let bot := if small then crossing true true else B
      let tip := top.lerp bot t.val
      paper + gold (guides small 4) + Ink.segment top tip + rust (draw tip) +
        (if t.val = 1 then (if small then (draw mid).label "M" else (draw B).label "B") else figure [])
  else if k = 10 then frame + rust (draw (adjust B B mid t))
  else if k = 11 then frame + stroke cut t
  else frame + gold (draw cut) + (draw PF).label "P" +
    (Ink.segment mid PF + Ink.segment B PF).gray.dashed + rust (draw (adjust PF mid B t))

/-- Approach with the pencil lifted; lower it just before crossing the rim. -/
def approach (k : Nat) : CircularArc F :=
  let arc := transfer k
  {arc with finish := near arc.circle.center arc.finish true}

theorem approach_valid (k : Nat) : (approach k).Valid :=
  ⟨(transfer_valid k).1, (near_radius _ _ true).trans (transfer_valid k).2⟩

def walk (k : Nat) (t : Time) : Figure F :=
  let arc := transfer k
  let c := arc.circle.center
  let p := arc.finish
  let old := figure ((List.range k).map fun i =>
    let prev := transfer i
    tickMark prev.circle.center prev.finish)
  let paper := draw (Circle.through o B) + (draw B).label "B" + draw o +
    (Ink.segment B PF).gray.dashed + (draw PF).label "P" + gold old +
    figure ((List.range k).map fun i =>
      let prev := transfer i
      Ink.segment prev.circle.center prev.finish + (Ink.segment o prev.circle.center).gray.dashed)
  if t.val < 1/3 then
    paper + rust (draw (arcMotion (approach k) (Time.clamp (3*t.val))))
  else if t.val < 2/3 then
    paper + stroke (mark c p false) (Time.clamp (3*t.val-1))
  else
    let angle : CircularArc F := ⟨Circle.through o (o.lerp c (1/4)), o.lerp c (1/4),
      o.lerp p (1/4), .counterclockwise⟩
    let sector := (Ink.segment o c + Ink.segment o p).gray.dashed + gold (draw angle)
    paper + sector + Ink.segment c p + draw p +
      (if t.val = 1 then gold (tickMark c p)
       else gold (draw (mark c p false)) +
         stroke (mark c p true) (Time.clamp (3*t.val-2)))

end Draft
end Compass.Motion
