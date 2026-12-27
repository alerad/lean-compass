import Compass

open Compass

-- A direct import of Ink's plane, but not its rendering stack or the applications.
run_cmd do
  let env ← Lean.getEnv
  for n in [`Ink.Figure, `Ink.Scene, `Compass.Pent.tau, `Compass.Q5] do
    if env.contains n then throwError "Unexpected dependency: {n}"

example (p q : Ink.Point ℚ) : Compass.Obj ℚ := .line (Ink.Line.through p q)
example (p : Compass.Pt ℚ) : Ink.Point ℚ := p
example : Build.compile 2 (Build.midpoint ⟨0⟩ ⟨1⟩) = midpointProg := midpoint_compiles

example {K : Type} [Field K] [NeZero (2 : K)] {a b : Ink.Point K} {out : List (Obj K)}
    (h : Realizes midpointProg [.pt a, .pt b] out) :
    ∃ p, out[8]? = some (.pt p) ∧ IsMidpoint a b p :=
  midpointProg_isMidpoint h
