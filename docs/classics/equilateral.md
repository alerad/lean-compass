# Euclid I.1 · The missing apex

![Two circles drawn, with no apex appended](../assets/refusal.svg)

[Replay the refusal](../assets/refusal.svg). The circles look as though
they cross. Why didn’t the machine mark either point?

## Eliminate one coordinate

Take A = (0,0) and B = (1,0). An equilateral apex (x,y) must satisfy
both x² + y² = 1 and (x − 1)² + y² = 1. Subtraction gives x = 1/2,
so (2y)² = 3. A rational apex would give a rational square root of 3.

```lean
import Compass.Applications
open Compass

def ab : List (Obj ℚ) := [.pt ⟨0,0⟩, .pt ⟨1,0⟩]
def stopped := evalTrace ratSqrt euclidI1 ab

example : stopped.objects.length = 4 := by decide +kernel
example : stopped.rest = [.meetCC 2 3 true] := by decide +kernel
example : ¬ ∃ out, Realizes euclidI1 ab out :=
  euclidI1_impossible
    ((SqrtOracle.eq_none_iff ratSqrt_complete 3).mp (by decide +kernel))
    (by decide +kernel)
```

The trace keeps two givens and two circles. The last proof excludes
*both* choices of apex. The [general proof](../../Compass/Classics/Equilateral.lean)
uses nonzero squared separation rather than assuming a unit horizontal base.

## Can the midpoint exist without the apex?

Compare the [seven-step bisector](midpoint.md). Its first two circles
are exactly these. We can **name** their common horizontal coordinate
1/2 without being able to **mark** either apex over ℚ. So the midpoint
has rational coordinates even though that particular recipe needs
irrational intermediate points. A failed recipe need not mean a missing
answer.

## Would a larger field help?

Adjoin √3 and you can write the apices as (1/2, ±√3/2). But enlarging
the field in a different direction need not help. The animation uses
the **pentagon field**, not ℚ. It too lacks √3. In that field,
[Pent.euclidI1_refused](../../Compass/Applications/Obstructions.lean)
covers every oracle and every pair of distinct givens.

[← Midpoint](midpoint.md) · [Contents](../README.md) · [Golden cut →](golden-cut.md)
