import Compass
import Compass.Fields
import Compass.Applications.Obstructions
import Compass.Classics.GoldenCut
import Compass.Classics.Pentagon
import Compass.Classics.Equilateral

namespace Compass

/- **The golden cut lands on `P = (1/φ, 0)` or `P' = (−φ, 0)`.** -/
example {out : List (Obj Q5)} (h : Realizes goldenCut gGivens out) :
    out[6]? = some (.pt P) ∨ out[6]? = some (.pt P') :=
  goldenCut_complete h

/- **Conjugation carries the golden cut to itself, and `P` to `P'`.** -/
example {out : List (Obj Q5)} (h : Realizes goldenCut gGivens out) :
    Realizes goldenCut gGivens (out.map (Obj.map Q5.conj)) :=
  goldenCut_twin h

/- **Stepping `|BP|` around the circle returns to `B` after five steps.** -/
example :
    ∃ out, Realizes pentProg pentGivens out ∧ out[6]? = some (.pt PF) ∧
      out[9]? = some (.pt V1) ∧ out[11]? = some (.pt V2) ∧ out[13]? = some (.pt V3) ∧
      out[15]? = some (.pt V4) ∧ out[17]? = some (.pt B) :=
  pentProg_runs

/- **The same construction with the other roots traces the pentagram.** -/
example :
    ∃ out, Realizes pentProg pentGivens out ∧ out[6]? = some (.pt PF') ∧
      out[9]? = some (.pt V3) ∧ out[11]? = some (.pt V1) ∧ out[13]? = some (.pt V4) ∧
      out[15]? = some (.pt V2) ∧ out[17]? = some (.pt B) :=
  pentagram_runs

/- **The pentagon field has no equilateral triangles.** -/
example {c e X : Point F} (hce : c ≠ e) :
    ¬ ((Circle.through c e).On X ∧ (Circle.through e c).On X) :=
  Pent.no_equilateral hce

#check Pent.not_sq_three
#check Pent.not_sq_neg_one
#check Pent.dist2_ne_zero
#check Pent.euclidI1_refused
#check Pent.sixth_roots_refused

#check P_mul_phi
#check P'_eq
#check goldenCut_runs
#check conj_P
#check side_eq
#check diagonal_eq
#check tau_side
#check tau_vertices
#check pentProg_twin

end Compass

run_cmd Lean.Elab.Command.liftCoreM Compass.checkAxioms
