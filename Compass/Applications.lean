import Compass
import Compass.Fields
import Compass.Applications.Obstructions
import Compass.Classics.GoldenCut
import Compass.Classics.Pentagon
import Compass.Classics.Equilateral

namespace Compass

/-- **The golden cut lands on `P = (1/φ, 0)` or `P' = (−φ, 0)`.** -/
headline goldenCut_complete {out : List (Obj Q5)} (h : Realizes goldenCut gGivens out) :
    out[6]? = some (.pt P) ∨ out[6]? = some (.pt P')

/-- **Conjugation carries the golden cut to itself, and `P` to `P'`.** -/
headline goldenCut_twin {out : List (Obj Q5)} (h : Realizes goldenCut gGivens out) :
    Realizes goldenCut gGivens (out.map (Obj.map Q5.conj))

/-- **Stepping `|BP|` around the circle returns to `B` after five steps.** -/
headline pentProg_runs :
    ∃ out, Realizes pentProg pentGivens out ∧ out[6]? = some (.pt PF) ∧
      out[9]? = some (.pt V1) ∧ out[11]? = some (.pt V2) ∧ out[13]? = some (.pt V3) ∧
      out[15]? = some (.pt V4) ∧ out[17]? = some (.pt B)

/-- **The same construction with the other roots traces the pentagram.** -/
headline pentagram_runs :
    ∃ out, Realizes pentProg pentGivens out ∧ out[6]? = some (.pt PF') ∧
      out[9]? = some (.pt V3) ∧ out[11]? = some (.pt V1) ∧ out[13]? = some (.pt V4) ∧
      out[15]? = some (.pt V2) ∧ out[17]? = some (.pt B)

/-- **The pentagon field has no equilateral triangles.** -/
headline Pent.no_equilateral {c e X : Point F} (hce : c ≠ e) :
    ¬ ((Circle.through c e).On X ∧ (Circle.through e c).On X)

#headlines [Pent.not_sq_three, Pent.not_sq_neg_one, Pent.dist2_ne_zero,
  Pent.euclidI1_refused, Pent.sixth_roots_refused]

#headlines [P_mul_phi, P'_eq, goldenCut_runs, conj_P, side_eq, diagonal_eq,
  tau_side, tau_vertices, pentProg_twin]

end Compass

#audit_axioms Compass
