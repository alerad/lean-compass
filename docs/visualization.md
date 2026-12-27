# Visualization · Follow a point through a run

![The two runs in a shared window](assets/twins.svg)

The point at the bottom of each drawing occurs twice. It is both a
given and the last point constructed. How do you select just one of them?

## Inspect a history

Open [Explore.lean](../Examples/Explore.lean) in the Lean infoview, or
try this independent file after `lake build Compass.Ink`:

```lean
import Compass.Ink
open Compass

#explore twinPanels
#explore (pentagonScene.beside pentagonScene.graph).linked
#explore (pentagonScene.dependents 6)
#animate pentReplay with {playback := .once, camera := .fixed ((-3,-3),(3,3))}
```

1. In the twins, hide the polygon overlay. Select reference 9. It follows
   the first constructed vertex, not the nearest screen position.
2. At the bottom point, use Tab to cycle between 3 and 17. Their coordinates
   agree but their dependencies do not.
3. In the graph, inspect 8. The step reads 3, 3 and 6: one point serves
   both as centre and as an endpoint of the opening. The graph shows
   two distinct parents.
4. Scrub the replay. Four givens and fourteen steps give fifteen frames,
   including the starting environment.

## Make your own view

For a single object use `Ink.draw`. For a list use `drawRun`, which
assigns each mark its environment index. `drawRun_references` proves
that these indices are exactly the range from zero through length minus one.
When combining independent histories, use `mapRefs` to keep their IDs apart.

With a realization `h`, `runScene fmt h` adds descriptions, exact-value
strings and dependencies. Use `toString` for rational coordinates or
`exactF` for the pentagon field. An evidence link opens a declaration;
it does not certify that you attached it to the right mark.

| If you want to… | Use |
| --- | --- |
| Compare views | `beside`, `linked`, then `shared` for a common geometric scale |
| Replay certified prefixes | `runTimeline fmt h` |
| Show a stopped computation | `traceTimeline fmt trace` |
| Illustrate a moving tool | `Ink.Storyboard` and `swingArc` or `ruleSegment` |

The timeline keeps exact scene coordinates until preparation. The
[SVG export](assets/pentagon-replay.svg) shows the frames, but does not include
the Lean inspector. See [export commands](../Examples/README.md).

[← Instruments](instruments.md) · [Contents](README.md) · [Field theory →](field-theory.md)
