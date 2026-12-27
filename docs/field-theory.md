# Field theory · What does failure prove?

A square-root oracle may return a root or decline. **Soundness** says
every answer squares to the input. **Completeness** says it never
declines a square in its own field. It need not find a root in a larger one.

```lean
import Compass.Applications
open Compass

example : ratSqrt.sqrt? 3 = none := by decide +kernel
example : ¬ ∃ r : ℚ, r ^ 2 = 3 :=
  (SqrtOracle.eq_none_iff ratSqrt_complete 3).mp (by decide +kernel)
```

The first statement records what a function did. The second rules out
every rational candidate. The bridge is `ratSqrt_complete`.

## Even a complete oracle can choose a dead end

Start with a unit circle centred at the origin and its horizontal diameter.
Pick a crossing X, then rule the line through X and (1,0). If X is (1,0)
the line step fails. If X is (−1,0) it succeeds. Both roots were available.

```lean
import Compass.Applications
open Compass

def points : List (Obj ℚ) := [.pt ⟨0,0⟩, .pt ⟨1,0⟩]
def branch (flag : Bool) : List Step :=
  [.line 0 1, .circle 0 1, .meetLC 2 3 flag, .line 4 1]

example : eval ratSqrt (branch true) points = none := by decide +kernel
example : (eval ratSqrt (branch false) points).isSome := by decide +kernel
```

`eval_eq_none_iff` with completeness rules out a next step **at the
reached prefix**. For global impossibility one needs an argument covering
all choices, as in [Euclid I.1](classics/equilateral.md).

## Change the field or the observer?

The [quadratic oracle](../Compass/Fields/Sqrt.lean) lifts a base oracle
to a field obtained by adjoining a square root. Compass uses ℚ, then
`Q5` = ℚ(√5), then `F` = Q5(sin 36°). The
[completeness proofs](../Compass/Fields/Complete.lean) are separate
from the executable functions.

A field embedding transports an entire realization via `Realizes.map`.
It preserves equations, not necessarily the order used to choose an arc.
A display projection, by contrast, approximates coordinates for Ink and
need not preserve any field operations. `twin_projection` shows why
transport by τ followed by observation gives the same projected drawing
as observing the original through the composed observer.

[← Visualization](visualization.md) · [Contents](README.md) · [Midpoint →](classics/midpoint.md)
