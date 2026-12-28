# Explore a construction

[John Dee’s Monas](../docs/historical/monas.md) · [Example and gallery generator](Monas.lean)

[Four short swings and a straightedge](../docs/assets/bisector.svg) · [Lean source](Bisector.lean)

In the bisector storyboard, the two strokes about A share reference 3,
and both strokes about B share reference 4. The instruments lift at the
end of each stroke. The proof of the construction is `Bisector.runs`;
`Bisector.unique` explains why the arcs distinguish the two roots.

[Constructing a pentagon and a pentagram](../docs/classics/pentagon.md) · [Lean source](Pentagon.lean)

![Two realizations of the same program](../docs/assets/twins.svg)

[Pentagon replay](../docs/assets/pentagon-replay.svg) · [Euclid I.1 refusal](../docs/assets/refusal.svg)

For the field-generic API alone, import `Compass.Ink.Scene`.
`#animate` prepares exact timelines for display; `inspectTimeline` is the optional
projected inspector view.

From the project root run `lake build Compass.Ink`, then open
[Explore.lean](Explore.lean) with the Lean infoview. Hover or pin a mark.
Hide the polygon layer to pick the points underneath. Use Tab to reach
coincident marks: 3 and 17 are different occurrences of B.

* Compare 6 (golden cut), 9 (V1 versus V3) and 17 (B in both). The right
  environment is the image under τ, not a fresh evaluation. The final
  comparison instead changes the observer; see `twin_projection`.
* In the graph follow 8 back to 3 and 6. Its compass operands are 3,3,6:
  descriptions preserve repeats, dependency edges collapse them.
* Scrub from the givens to step 14. Each prefix has a `Realizes.take` proof.
  Polygon chords are overlays with two references, not construction outputs.
* In the last Euclid I.1 frame select either circle. The projected circles
  cross, but 3 has no square root in the field. Here `euclidI1_impossible`
  rules out **all** branches. A general `evalTrace` only records where this
  oracle stopped; even a complete oracle certifies only the reached prefix.
  Declaration links show Lean statements, not proofs about the selected mark.

For your own run, use `runScene fmt h` or `runTimeline fmt h` with a scalar
formatter and a realization (e.g. `eval_sound oracle heval`). For partial
evaluations use `traceTimeline fmt (evalTrace oracle program givens)`.
These require only the optional adapter; the trace itself imports no Ink.

Regenerate the gallery and check the adapter:

```sh
lake env lean --run Examples/Explore.lean
lake env lean --run Examples/Bisector.lean
lake env lean --run Examples/Monas.lean
lake env lean Tests/Ink.lean
```

Optional browser regression: `python3 Tests/Gallery.py` with Playwright and Chromium installed.
