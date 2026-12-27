import Compass.Meet.CC

/-!
# Constructions as data

Story: `Compass`.

A construction is a list of `Step`s run against an environment of objects (the givens first).
Each step refers to earlier objects by position and appends one new object. A crossing step
carries a `Bool` branch, used only by evaluators: as a statement, a step may take **either**
crossing, because the field does not know which one is "left".

* `Obj`, `getPt`, `getLine`, `getCircle`: objects and typed lookups.
* `Step`: `line`, `circle` (collapsing compass), `compass` (non-collapsing), `meetLL`, `meetLC`,
  `meetCC`.
* `StepOK`: what a step may produce. Lines need distinct points, crossings need a crossing to
  exist (`det ≠ 0`, `norm2 ≠ 0`) and a root `δ` of the discriminant.
* `Realizes prog env out`: running `prog` from `env` can end in `out`; `realizes_nil_iff`,
  `realizes_cons_iff` unfold it, `Realizes.length_eq` counts it.
* Field transport is in `Compass.Construction.Transport`.
-/

namespace Compass

variable {K : Type*} [Field K]

/-- An object of the plane. -/
inductive Obj (K : Type*)
  | pt (p : Point K)
  | line (M : Line K)
  | circle (C : Circle K)
  deriving DecidableEq, Repr

def Obj.asPt : Obj K → Option (Point K)
  | .pt p => some p
  | _ => none

def Obj.asLine : Obj K → Option (Line K)
  | .line M => some M
  | _ => none

def Obj.asCircle : Obj K → Option (Circle K)
  | .circle C => some C
  | _ => none

/-- The point at position `i`, if there is one. -/
def getPt (env : List (Obj K)) (i : ℕ) : Option (Point K) := env[i]?.bind Obj.asPt
/-- The line at position `i`, if there is one. -/
def getLine (env : List (Obj K)) (i : ℕ) : Option (Line K) := env[i]?.bind Obj.asLine
/-- The circle at position `i`, if there is one. -/
def getCircle (env : List (Obj K)) (i : ℕ) : Option (Circle K) := env[i]?.bind Obj.asCircle

/-- One step of a construction; arguments are positions of earlier objects. -/
inductive Step
  /-- The line through two points. -/
  | line (i j : ℕ)
  /-- The circle about the point `o` through the point `p`. -/
  | circle (o p : ℕ)
  /-- The circle about `o` with opening `|ab|`. -/
  | compass (o a b : ℕ)
  /-- The crossing of two lines. -/
  | meetLL (i j : ℕ)
  /-- A crossing of a line and a circle; `pos` picks the branch for evaluators. -/
  | meetLC (l c : ℕ) (pos : Bool)
  /-- A crossing of two circles; `pos` picks the branch for evaluators. -/
  | meetCC (c d : ℕ) (pos : Bool)
  deriving DecidableEq, Repr

/-- The objects a step may produce from `env`. -/
def StepOK (env : List (Obj K)) : Step → Obj K → Prop
  | .line i j, o => ∃ p q, getPt env i = some p ∧ getPt env j = some q ∧ dist2 p q ≠ 0 ∧
      o = .line (Line.through p q)
  | .circle i j, o => ∃ c p, getPt env i = some c ∧ getPt env j = some p ∧
      o = .circle (Circle.through c p)
  | .compass i j k, o => ∃ c a b, getPt env i = some c ∧ getPt env j = some a ∧
      getPt env k = some b ∧ o = .circle (Circle.compass c a b)
  | .meetLL i j, o => ∃ M N, getLine env i = some M ∧ getLine env j = some N ∧ Line.det M N ≠ 0 ∧
      o = .pt (meetLL M N)
  | .meetLC i j _, o => ∃ M C δ, getLine env i = some M ∧ getCircle env j = some C ∧
      M.norm2 ≠ 0 ∧ δ ^ 2 = disc M C ∧ o = .pt (meetLC M C δ)
  | .meetCC i j _, o => ∃ C D δ, getCircle env i = some C ∧ getCircle env j = some D ∧
      (radAxis C D).norm2 ≠ 0 ∧ δ ^ 2 = discCC C D ∧ o = .pt (meetCC C D δ)

/-- Running `prog` from `env` can end in `out` (each step appends what it produces). -/
inductive Realizes : List Step → List (Obj K) → List (Obj K) → Prop
  | nil (env : List (Obj K)) : Realizes [] env env
  | cons {s : Step} {ss : List Step} {env out : List (Obj K)} {o : Obj K} :
      StepOK env s o → Realizes ss (env ++ [o]) out → Realizes (s :: ss) env out

@[simp] theorem realizes_nil_iff {env out : List (Obj K)} : Realizes [] env out ↔ out = env := by
  constructor
  · rintro ⟨⟩; rfl
  · rintro rfl; exact .nil _

@[simp] theorem realizes_cons_iff {s : Step} {ss : List Step} {env out : List (Obj K)} :
    Realizes (s :: ss) env out ↔ ∃ o, StepOK env s o ∧ Realizes ss (env ++ [o]) out := by
  constructor
  · rintro ⟨⟩; exact ⟨_, ‹_›, ‹_›⟩
  · rintro ⟨o, h, h'⟩; exact .cons h h'

theorem Realizes.length_eq {prog : List Step} {env out : List (Obj K)}
    (h : Realizes prog env out) : out.length = env.length + prog.length := by
  induction h with
  | nil => simp
  | cons _ _ ih => simp [ih]; omega

end Compass
