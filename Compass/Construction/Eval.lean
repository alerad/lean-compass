import Compass.Construction.Basic

/-!
# Running a construction

Story: `Compass`.

To run a construction a field needs square roots, at least of the discriminants that occur. A
`SqrtOracle` supplies some of them; it may fail, but whatever it returns is a root (`sound`).
The branch flag of a crossing step picks the oracle's root or its negative.

* `SqrtOracle`: partial square roots, sound by construction.
* `evalStep`, `eval`: a computable run; `none` when a step is degenerate or a root is missing.
* `evalStep_sound`, `eval_sound`: **a successful run is a realization.** So a concrete fact about
  a construction can be checked by computing, then transported with `Realizes.map`.
-/

namespace Compass

variable {K : Type*} [Field K]

/-- Square roots, partially: whatever is returned squares to the input. -/
structure SqrtOracle (K : Type*) [Field K] where
  sqrt? : K → Option K
  sound : ∀ {x r : K}, sqrt? x = some r → r ^ 2 = x

theorem branch_sq {x r : K} (hr : r ^ 2 = x) (pos : Bool) : (if pos then r else -r) ^ 2 = x := by
  cases pos <;> simp [hr]

variable [DecidableEq K] (O : SqrtOracle K)

/-- One step, computed. -/
def evalStep (env : List (Obj K)) : Step → Option (Obj K)
  | .line i j => do
    let p ← getPt env i
    let q ← getPt env j
    if dist2 p q = 0 then none else pure (.line (Line.through p q))
  | .circle i j => do
    let c ← getPt env i
    let p ← getPt env j
    pure (.circle (Circle.through c p))
  | .compass i j k => do
    let c ← getPt env i
    let a ← getPt env j
    let b ← getPt env k
    pure (.circle (Circle.compass c a b))
  | .meetLL i j => do
    let M ← getLine env i
    let N ← getLine env j
    if Line.det M N = 0 then none else pure (.pt (meetLL M N))
  | .meetLC i j pos => do
    let M ← getLine env i
    let C ← getCircle env j
    if M.norm2 = 0 then none else
    let r ← O.sqrt? (disc M C)
    pure (.pt (meetLC M C (if pos then r else -r)))
  | .meetCC i j pos => do
    let C ← getCircle env i
    let D ← getCircle env j
    if (radAxis C D).norm2 = 0 then none else
    let r ← O.sqrt? (discCC C D)
    pure (.pt (meetCC C D (if pos then r else -r)))

/-- A whole construction, computed. -/
def eval : List Step → List (Obj K) → Option (List (Obj K))
  | [], env => some env
  | s :: ss, env => (evalStep O env s).bind fun o => eval ss (env ++ [o])

theorem evalStep_sound {env : List (Obj K)} {s : Step} {o : Obj K}
    (h : evalStep O env s = some o) : StepOK env s o := by
  cases s with
  | line i j =>
    simp only [evalStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, q, hq, h⟩ := h
    split_ifs at h with hd
    exact ⟨p, q, hp, hq, hd, (Option.some.inj h).symm⟩
  | circle i j =>
    simp only [evalStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, p, hp, h⟩ := h
    exact ⟨c, p, hc, hp, (Option.some.inj h).symm⟩
  | compass i j k =>
    simp only [evalStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, a, ha, b, hb, h⟩ := h
    exact ⟨c, a, b, hc, ha, hb, (Option.some.inj h).symm⟩
  | meetLL i j =>
    simp only [evalStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨M, hM, N, hN, h⟩ := h
    split_ifs at h with hd
    exact ⟨M, N, hM, hN, hd, (Option.some.inj h).symm⟩
  | meetLC i j pos =>
    simp only [evalStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨M, hM, C, hC, h⟩ := h
    by_cases hn : M.norm2 = 0
    · rw [ite_eq_left hn] at h; cases h
    rw [ite_eq_right hn] at h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨M, C, _, hM, hC, hn, branch_sq (O.sound hr) pos, (Option.some.inj h).symm⟩
  | meetCC i j pos =>
    simp only [evalStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨C, hC, D, hD, h⟩ := h
    by_cases hn : (radAxis C D).norm2 = 0
    · rw [ite_eq_left hn] at h; cases h
    rw [ite_eq_right hn] at h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨C, D, _, hC, hD, hn, branch_sq (O.sound hr) pos, (Option.some.inj h).symm⟩

/-- **A successful run is a realization.** -/
theorem eval_sound {prog : List Step} {env out : List (Obj K)} (h : eval O prog env = some out) :
    Realizes prog env out := by
  induction prog generalizing env with
  | nil => simp only [eval, Option.some.injEq] at h; subst h; exact .nil _
  | cons s ss ih =>
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.1 h
    exact .cons (evalStep_sound O ho) (ih h)

end Compass
