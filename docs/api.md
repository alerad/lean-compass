# API and source map

Choose the narrowest import that covers your question. The links below
open the Lean definitions and proofs. In the editor, use `#check` for
a declaration’s type and `#print` for its definition.

| Import | Use it for |
| --- | --- |
| [Compass](../Compass.lean) | Exact plane, crossings, programs, traces, midpoint and Euclid I.1 |
| [Compass.Instruments](../Compass/Instruments.lean) | Instrument poses and constraints without rendering |
| [Compass.Fields.Sqrt](../Compass/Fields/Sqrt.lean) | `ratSqrt` and `quadSqrt` |
| [Compass.Fields](../Compass/Fields.lean) | Quadratic extensions and complete oracles |
| [Compass.Applications](../Compass/Applications.lean) | Golden cut, pentagon and field obstructions |
| [Compass.Ink.Scene](../Compass/Ink/Scene.lean) | Construction histories and timelines |
| [Compass.Ink](../Compass/Ink.lean) | Widgets, application scenes and instrument clips |

## Find a proof

| Question | Declarations |
| --- | --- |
| What objects may a step append? | [Obj, Step, StepOK, Realizes](../Compass/Construction/Basic.lean) |
| How do I avoid hard-coded indices? | [PointRef, RootBranch, Build.compile](../Compass/Construction/Builder.lean) |
| Did this computation produce a legal result? | [evalStep_sound, eval_sound](../Compass/Construction/Eval.lean) |
| What follows from a refusal? | [evalStep_isSome_iff, eval_eq_none_iff](../Compass/Construction/Complete.lean) |
| Which prefix ran? | [evalTrace, RunTrace.realizes, RunTrace.no_next_of_complete](../Compass/Construction/Trace.lean) |
| Can I change fields? | [StepOK.map, Realizes.map](../Compass/Construction/Transport.lean) |
| Are both arcs incident? | [mem_arcCrossings_iff, arcMeet_stepOK](../Compass/Construction/Restricted.lean) |
| What points do two drawn curves share? | [line_line_support, line_circle_support, circle_circle_support](../Compass/Ink/Support.lean) |
| Do indices survive drawing? | [drawRun_references, drawRun_map](../Compass/Ink/Basic.lean) |
| Does the pencil stay on the stroke? | [arcMotion_on, arcMotion_locus_subset, StraightedgePose.guides_pencil](../Compass/Ink/Instruments.lean) |
| Does observation commute with transport? | [twin_projection](../Compass/Ink/Projection.lean) |

## Maintain this guide

From the repository root, run `lake build Compass.Ink` and then
`python3 Tests/Manual.py` to check the local links and elaborate every
Lean block independently. Run `python3 scripts/build-docs.py` with Python-Markdown
installed to regenerate the browser edition. The Lean exporters write to
[the shared asset directory](assets/), with sources and commands listed in
[provenance.json](assets/provenance.json).

[← Historical reconstruction](historical/monas.md) · [Contents](README.md)
