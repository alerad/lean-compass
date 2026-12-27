import Compass.Construction.Transport
import Compass.Fields.Q5

/-!
# The golden cut, and its Galois twin

Story: `Compass`.

The construction inside the logo `G`: on the unit circle with centre `O`, take the midpoint `M` of
the left radius and the bottom point `B`; the circle about `M` through `B` crosses the horizontal
diameter twice.

* `gGivens`, `goldenCut`: givens `O, (1, 0), M, B` and the four steps (positions `6` and `7` are
  the two crossings).
* `P`, `P'`, `P_mul_phi`, `P'_eq`: the crossings are `P = (1/φ, 0)` and `P' = (−φ, 0)`.
* `goldenCut_runs`: the construction can be carried out in `ℚ(√5)` (checked by computation).
* `goldenCut_complete`: every realization over `ℚ(√5)` puts `P` or `P'` at position `6`.
* `goldenCut_twin`, `conj_P`: conjugation `√5 ↦ −√5` fixes the givens, so it carries every
  realization to a realization, and it sends `P` to `P'`: **the two crossings of one arc are
  Galois twins.** (Order is not transported: `P` is inside the circle, `P'` outside.)
-/

namespace Compass

open Q5

/-- `O = (0,0)`, `C = (1,0)`, `M = (−1/2, 0)`, `B = (0, −1)`. -/
def gGivens : List (Obj Q5) := [.pt ⟨0, 0⟩, .pt ⟨1, 0⟩, .pt ⟨-1 / 2, 0⟩, .pt ⟨0, -1⟩]

/-- Diameter `OC`, circle about `M` through `B`, its two crossings with the diameter. -/
def goldenCut : List Step := [.line 0 1, .circle 2 3, .meetLC 4 5 true, .meetLC 4 5 false]

/-- `(1/φ, 0) = ((√5 − 1)/2, 0)`. -/
def P : Point Q5 := ⟨⟨-1 / 2, 1 / 2⟩, 0⟩
/-- `(−φ, 0)`. -/
def P' : Point Q5 := ⟨⟨-1 / 2, -1 / 2⟩, 0⟩

theorem P_mul_phi : P.x * phi = 1 := by decide +kernel
theorem P'_eq : P'.x = -phi := by decide +kernel

theorem goldenCut_runs :
    ∃ out, Realizes goldenCut gGivens out ∧
      out[6]? = some (.pt P) ∧ out[7]? = some (.pt P') := by
  have h : (eval oracle goldenCut gGivens).map (fun out => (out[6]?, out[7]?)) =
      some (some (.pt P), some (.pt P')) := by decide +kernel
  obtain ⟨out, hout, hpq⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at hpq
  exact ⟨out, eval_sound oracle hout, hpq.1, hpq.2⟩

theorem goldenCut_complete {out : List (Obj Q5)} (h : Realizes goldenCut gGivens out) :
    out[6]? = some (.pt P) ∨ out[6]? = some (.pt P') := by
  simp only [goldenCut, realizes_cons_iff, realizes_nil_iff] at h
  obtain ⟨o4, h4, o5, h5, o6, h6, o7, -, rfl⟩ := h
  obtain ⟨p, q, hp, hq, -, rfl⟩ := h4
  simp [gGivens, getPt, Obj.asPt] at hp hq; subst hp hq
  obtain ⟨c, p, hc, hp, rfl⟩ := h5
  simp [gGivens, getPt, Obj.asPt] at hc hp; subst hc hp
  obtain ⟨M, C, δ, hM, hC, -, hδ, rfl⟩ := h6
  simp [gGivens, getLine, getCircle, Obj.asLine, Obj.asCircle] at hM hC; subst hM hC
  have hd : disc (Line.through ⟨0, 0⟩ ⟨1, 0⟩) (Circle.through ⟨-1 / 2, 0⟩ ⟨0, -1⟩) =
      (⟨0, 1 / 2⟩ : Q5) ^ 2 := by decide +kernel
  rw [hd, sq_eq_sq_iff_eq_or_eq_neg] at hδ
  simp only [gGivens, List.cons_append, List.nil_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.some.injEq, Obj.pt.injEq]
  rcases hδ with rfl | rfl
  · left; decide +kernel
  · right; decide +kernel

theorem conj_P : P.map conj = P' := by decide +kernel

theorem goldenCut_twin {out : List (Obj Q5)} (h : Realizes goldenCut gGivens out) :
    Realizes goldenCut gGivens (out.map (Obj.map conj)) := by
  have hg : gGivens.map (Obj.map conj) = gGivens := by decide +kernel
  simpa [hg] using h.map conj

end Compass
