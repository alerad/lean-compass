import Compass.Construction.Restricted
import Compass.Construction.Builder
import Compass.Construction.Transport
import Compass.Construction.Basic
import Compass.Construction.Eval
import Compass.Construction.Complete
import Compass.Construction.Trace
import Headline

/-!
# Construction: compass work as data

A construction is a list of `Step`s (line, collapsing circle, non-collapsing compass, and the
three kinds of crossing) run against a list of givens; each step names earlier objects by
position and appends one object. `Realizes prog givens out` says a run can end in `out`. A
crossing step may take **either** crossing, so a theorem about all realizations holds whichever
way the drawer went, and in every field where the run is possible.

Two tools make it usable:

* **Transport.** A field map carries every realization to a realization (`Realizes.map`). With
  a Galois conjugation this produces twins: same construction, other roots.
* **Computation.** Given square roots (`SqrtOracle`), `eval` runs a construction, and a
  successful run is a realization (`eval_sound`). Over a computable field such as `ℚ(√5)`, a
  concrete claim is then checked by `decide +kernel`, with no extra axioms.
* **Completeness, separately.** An oracle is complete when it finds a root of every square.
  Then `eval` refuses exactly when it reaches a stage that no step can continue
  (`eval_eq_none_iff`): a refusal is an impossibility in the field, not a missed root.
-/

namespace Compass

/-- **A field map carries every realization to a realization of the same construction.** -/
headline Realizes.map {K L : Type*} [Field K] [Field L] (f : K →+* L) {prog : List Step}
    {env out : List (Obj K)} (h : Realizes prog env out) :
    Realizes prog (env.map (Obj.map f)) (out.map (Obj.map f))

/-- **A successful run is a realization.** -/
headline (axioms := [propext, Quot.sound]) eval_sound {K : Type*} [Field K] [DecidableEq K] (O : SqrtOracle K) {prog : List Step}
    {env out : List (Obj K)} (h : eval O prog env = some out) : Realizes prog env out

/-- **With a complete oracle, `eval` refuses only where no step can continue.** -/
headline (axioms := [propext, Quot.sound]) eval_eq_none_iff {K : Type*} [Field K]
    [DecidableEq K] {O : SqrtOracle K} (hO : O.Complete) (prog : List Step) (env : List (Obj K)) :
    eval O prog env = none ↔ ∃ pre s post mid, prog = pre ++ s :: post ∧
      eval O pre env = some mid ∧ ¬ ∃ o, StepOK mid s o

#headlines [StepOK.map]

/-! Constructive: no `Classical.choice`. -/
#headline SqrtOracle.eq_none_iff [propext, Quot.sound]
#headline SqrtOracle.isSome_iff [propext, Quot.sound]
#headline eval_singleton_eq_none_iff [propext, Quot.sound]
#headline evalStep_isSome_iff [propext, Quot.sound]
#headline realizes_nil_iff [propext, Quot.sound]
#headline realizes_cons_iff [propext, Quot.sound]
#headline Realizes.length_eq [propext, Quot.sound]
#headline evalStep_sound [propext, Quot.sound]

end Compass
