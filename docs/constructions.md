# Constructions · From a recipe to a proof

A program is a list of instructions. Each successful instruction appends
one object: a point, line or circle. The same list can be interpreted as
a computation or as a mathematical relation.

## Write with names first

```lean
import Compass
import Compass.Fields.Sqrt
open Compass

def extend : Build PointRef := do
  let o : PointRef := ⟨0⟩
  let u : PointRef := ⟨1⟩
  let axis ← Build.line o u
  let ringC ← Build.circle u o
  Build.meetLC axis ringC .direct

def steps := Build.compile 2 extend
example : steps = [.line 0 1, .circle 1 0, .meetLC 2 3 true] := rfl

def start : List (Obj ℚ) := [.pt ⟨0,0⟩, .pt ⟨1,0⟩]
def trace := evalTrace ratSqrt steps start

example : trace.rest = [] := by decide +kernel
example : Realizes steps start trace.objects := by
  have h : trace.done = steps := by decide +kernel
  simpa only [h] using trace.realizes
```

`Build.compile 2` reserves two slots for the givens. The builder prevents
feeding a line reference to an operation requiring a point. It cannot
guarantee a manually supplied index is in scope or that the geometry is
nondegenerate.

## Read the instruction set

| Step | Reads | Appends |
| --- | --- | --- |
| `line i j` | Two points with nonzero squared separation | Their line |
| `circle o p` | Centre and point on the rim | Circle through p |
| `compass o a b` | Centre and two endpoints of an opening | Circle of squared radius dist2 a b |
| `meetLL i j` | Two lines | Their unique crossing |
| `meetLC l c pos` | Line and circle | A crossing |
| `meetCC c d pos` | Two circles | A crossing |

## Choose the claim before the proof

- **This run works.** Show `eval O prog env = some out` and use
  `eval_sound`. A trace also carries a proof for the part that ran.
- **Every successful run has the desired result.** Assume `Realizes prog env out`.
  Unpack it with `realizes_cons_iff` and use the `StepOK` facts. This
  does not prove a run exists.
- **A prefix works.** Given a realization `h`, use `h.take n`. Its output
  retains the givens and the first n appended objects, up to the end of the run.

The flag `true` means take the oracle’s root; `false` means negate it.
`StepOK` deliberately accepts either root regardless of the flag. A
proof about every realization cannot silently assume “upper” or “left”.

[Builder](../Compass/Construction/Builder.lean) · [Semantics](../Compass/Construction/Basic.lean) · [Traces](../Compass/Construction/Trace.lean)

[← Geometry](geometry.md) · [Contents](README.md) · [Instruments →](instruments.md)
