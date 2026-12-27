import Compass.Construction.Transport
import Compass.Fields.Pent

/-!
# Stepping the pentagon, and its twin the pentagram

Story: `Compass`.

Continue the golden cut (`GoldenCut`): set the compass to `|BP|` and step it around the unit
circle from `B`. Each step is the crossing of the unit circle with the circle of radius `|BP|`
about the last vertex.

* `pentGivens`, `pentProg`: the givens of the golden cut, now over `F = ℚ(√5)(sin 36°)`, and the
  steps: positions `9, 11, 13, 15` are the vertices, position `17` is the fifth step.
* `V1`, `V2`, `V3`, `V4`: the vertices at `−18°, 54°, 126°, 198°`.
* `pentProg_runs`: **the fifth step returns to `B`** (checked by computation in `F`).
* `side_eq`, `diagonal_eq`: the five steps are equal, `|BP|`, and the diagonal is `φ` times the
  side.
* `pentProg_twin`, `tau_vertices`, `tau_side`: `τ` (`√5 ↦ −√5`, `sin 36° ↦ sin 72°`) fixes the
  givens, so it carries every realization to a realization of the same construction. It moves the
  opening `|BP|` (the side) to `|BP'|` (the diagonal), and the vertices `V1, V2, V3, V4` to
  `V3, V1, V4, V2`: **the twin of stepping the pentagon is stepping the pentagram**
  `B → V3 → V1 → V4 → V2 → B` (`pentagram_runs`).
-/

namespace Compass

open Pent

/-- `O = (0,0)`, `C = (1,0)`, `M = (−1/2, 0)`, `B = (0, −1)`, over `F`. -/
def pentGivens : List (Obj F) := [.pt ⟨0, 0⟩, .pt ⟨1, 0⟩, .pt ⟨-1 / 2, 0⟩, .pt ⟨0, -1⟩]

/-- The golden cut `P` (position `6`), the unit circle (`7`), then five compass steps of opening
`|BP|`, each crossing the unit circle. -/
def pentProg : List Step :=
  [.line 0 1, .circle 2 3, .meetLC 4 5 true, .circle 0 3,
   .compass 3 3 6, .meetCC 7 8 true,
   .compass 9 3 6, .meetCC 7 10 true,
   .compass 11 3 6, .meetCC 7 12 true,
   .compass 13 3 6, .meetCC 7 14 true,
   .compass 15 3 6, .meetCC 7 16 true]

/-- `B = (0, −1)`. -/
def B : Point F := ⟨0, -1⟩
/-- `(cos 18°, −sin 18°) = (φ·s, −(√5 − 1)/4)`. -/
def V1 : Point F := ⟨⟨0, ⟨1 / 2, 1 / 2⟩⟩, ⟨⟨1 / 4, -1 / 4⟩, 0⟩⟩
/-- `(cos 54°, sin 54°) = (s, φ/2)`. -/
def V2 : Point F := ⟨⟨0, 1⟩, ⟨⟨1 / 4, 1 / 4⟩, 0⟩⟩
/-- `(−s, φ/2)`. -/
def V3 : Point F := ⟨⟨0, -1⟩, ⟨⟨1 / 4, 1 / 4⟩, 0⟩⟩
/-- `(−φ·s, −(√5 − 1)/4)`. -/
def V4 : Point F := ⟨⟨0, ⟨-1 / 2, -1 / 2⟩⟩, ⟨⟨1 / 4, -1 / 4⟩, 0⟩⟩

/-- `P = (1/φ, 0)` and `P' = (−φ, 0)` in `F`. -/
def PF : Point F := ⟨ofQ5 ⟨-1 / 2, 1 / 2⟩, 0⟩
def PF' : Point F := ⟨ofQ5 ⟨-1 / 2, -1 / 2⟩, 0⟩

/-- **The fifth step returns to `B`.** -/
theorem pentProg_runs :
    ∃ out, Realizes pentProg pentGivens out ∧ out[6]? = some (.pt PF) ∧
      out[9]? = some (.pt V1) ∧ out[11]? = some (.pt V2) ∧ out[13]? = some (.pt V3) ∧
      out[15]? = some (.pt V4) ∧ out[17]? = some (.pt B) := by
  have h : (eval oracle pentProg pentGivens).map
      (fun out => [out[6]?, out[9]?, out[11]?, out[13]?, out[15]?, out[17]?]) =
      some [some (.pt PF), some (.pt V1), some (.pt V2), some (.pt V3), some (.pt V4),
        some (.pt B)] := by decide +kernel
  obtain ⟨out, hout, hv⟩ := Option.map_eq_some_iff.1 h
  simp only [List.cons.injEq, and_true] at hv
  exact ⟨out, eval_sound oracle hout, hv⟩

/-- **The five steps are equal: each is `|BP|`.** -/
theorem side_eq :
    dist2 B V1 = dist2 B PF ∧ dist2 V1 V2 = dist2 B PF ∧ dist2 V2 V3 = dist2 B PF ∧
      dist2 V3 V4 = dist2 B PF ∧ dist2 V4 B = dist2 B PF := by decide +kernel

/-- **Diagonal = `φ` × side** (squared). -/
theorem diagonal_eq : dist2 B V2 = φ ^ 2 * dist2 B V1 := by decide +kernel

/-- **`τ` moves the side to the diagonal**: `|BP|` to `|BP'|`. -/
theorem tau_side : tau (dist2 B PF) = dist2 B PF' ∧ dist2 B PF' = dist2 B V2 := by
  decide +kernel

/-- **`τ` sends the pentagon's vertices to the pentagram's order.** -/
theorem tau_vertices :
    B.map tau = B ∧ V1.map tau = V3 ∧ V2.map tau = V1 ∧ V3.map tau = V4 ∧ V4.map tau = V2 := by
  decide +kernel

/-- **`τ` carries every realization of the stepping to a realization.** -/
theorem pentProg_twin {out : List (Obj F)} (h : Realizes pentProg pentGivens out) :
    Realizes pentProg pentGivens (out.map (Obj.map tau)) := by
  have hg : pentGivens.map (Obj.map tau) = pentGivens := by decide +kernel
  simpa [hg] using h.map tau

/-- **The same steps with the other roots trace the pentagram** `B → V3 → V1 → V4 → V2 → B`,
with the compass opened to `|BP'|`, the diagonal. -/
theorem pentagram_runs :
    ∃ out, Realizes pentProg pentGivens out ∧ out[6]? = some (.pt PF') ∧
      out[9]? = some (.pt V3) ∧ out[11]? = some (.pt V1) ∧ out[13]? = some (.pt V4) ∧
      out[15]? = some (.pt V2) ∧ out[17]? = some (.pt B) := by
  obtain ⟨out, h, h6, h9, h11, h13, h15, h17⟩ := pentProg_runs
  have hP : PF.map tau = PF' := by decide +kernel
  obtain ⟨hB, h1, h2, h3, h4⟩ := tau_vertices
  refine ⟨_, pentProg_twin h, ?_⟩
  simp only [List.getElem?_map, h6, h9, h11, h13, h15, h17, Option.map_some, Obj.map, hP, hB,
    h1, h2, h3, h4, and_self]

end Compass
