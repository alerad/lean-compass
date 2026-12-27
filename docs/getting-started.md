# Your first construction

Place O at the origin and U one unit to its right. Draw the line OU.
Now draw a circle centred at U through O. Where does the line leave
the circle on the far side?

## Prepare a checkout

Install [elan](https://github.com/leanprover/elan) and Git. The
[Lake configuration](../lakefile.toml) pins Ink and Headline to Git commits.
No sibling folders or extra build tools are required. While private, all
three repositories require HTTPS Git access.

```sh
git clone https://github.com/alerad/lean-compass.git
cd lean-compass
lake exe cache get
lake build Compass
lake build Compass.Ink
```

The first builds the construction core. The second brings in the illustrated
examples and their dependencies. Each Lean block in this guide is a separate
file. Save this one as `First.lean` in the project root.

```lean
import Compass
import Compass.Fields.Sqrt
open Compass

def givenPoints : List (Obj ℚ) := [.pt ⟨0,0⟩, .pt ⟨1,0⟩]
def extendUnit : List Step :=
  [.line 0 1, .circle 1 0, .meetLC 2 3 true]

#eval (eval ratSqrt extendUnit givenPoints).bind (fun out => getPt out 4)

example : (eval ratSqrt extendUnit givenPoints).bind
    (fun out => getPt out 4) = some ⟨2,0⟩ := by decide +kernel
```

Run `lake env lean First.lean` or open the file in a Lean editor.
The evaluation prints a point with x = 2 and y = 0. The last declaration
asks Lean’s kernel to check that exact answer.

## Read the numbers

The two givens occupy slots 0 and 1. The machine appends the line at 2,
the circle at 3 and the selected crossing at 4. It keeps every earlier
object. `getPt` returns an optional point because a slot could be absent
or contain something else.

**Try it.** Change `true` to `false`. The assertion should fail. Change
the expected point to `⟨0,0⟩` and check again. You’ve returned to O, but
slot 4 and slot 0 still have different histories.

[Contents](README.md) · [Next: Geometry →](geometry.md)
