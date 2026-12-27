import Compass.Construction.Eval

/-!
# Complete oracles: a refusal is an impossibility

Story: `Compass`.

`eval_sound` says that whatever `eval` returns is a realization; it says nothing about a
refusal, which might only mean that the oracle missed a root. An oracle is **complete** when it
finds a square root of every square of the field. With a complete oracle a refusal is honest:
`eval` stops only at a stage where **no object at all** can be produced in the field. Soundness
and completeness are separate statements, with separate hypotheses.

* `SqrtOracle.Complete`, `SqrtOracle.isSome_iff`, `SqrtOracle.eq_none_iff`: the oracle answers
  exactly on the squares of the field.
* `evalStep_isSome_iff`: **with a complete oracle, a step is computed iff it can be realized.**
* `eval_eq_none_iff`: **`eval` refuses exactly when it reaches a stage that no step can
  continue**: some prefix runs to `mid` and the next step has no possible object over `mid`.
* `eval_singleton_eq_none_iff`: for one step, a refusal means that no realization exists.
-/

namespace Compass

variable {K : Type*} [Field K]

/-- An oracle is complete when it finds a square root of every square. -/
def SqrtOracle.Complete (O : SqrtOracle K) : Prop := ∀ {x r : K}, r ^ 2 = x → (O.sqrt? x).isSome

namespace SqrtOracle

variable {O : SqrtOracle K}

/-- A complete oracle answers exactly on the squares. -/
theorem isSome_iff (hO : O.Complete) (x : K) : (O.sqrt? x).isSome ↔ ∃ r, r ^ 2 = x := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
    exact ⟨r, O.sound hr⟩
  · rintro ⟨r, hr⟩; exact hO hr

/-- **A complete oracle refuses exactly the non-squares.** -/
theorem eq_none_iff (hO : O.Complete) (x : K) : O.sqrt? x = none ↔ ¬ ∃ r, r ^ 2 = x := by
  rw [← isSome_iff hO, Option.not_isSome_iff_eq_none]

end SqrtOracle

variable [DecidableEq K] {O : SqrtOracle K}

/-- **With a complete oracle, a step is computed exactly when it can be realized.** -/
theorem evalStep_isSome_iff (hO : O.Complete) (env : List (Obj K)) (s : Step) :
    (evalStep O env s).isSome ↔ ∃ o, StepOK env s o := by
  constructor
  · intro h
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 h
    exact ⟨o, evalStep_sound O ho⟩
  rintro ⟨o, ho⟩
  cases s with
  | line i j =>
    obtain ⟨p, q, hp, hq, hd, -⟩ := ho
    simp [evalStep, hp, hq, hd]
  | circle i j =>
    obtain ⟨c, p, hc, hp, -⟩ := ho
    simp [evalStep, hc, hp]
  | compass i j k =>
    obtain ⟨c, a, b, hc, ha, hb, -⟩ := ho
    simp [evalStep, hc, ha, hb]
  | meetLL i j =>
    obtain ⟨M, N, hM, hN, hd, -⟩ := ho
    simp [evalStep, hM, hN, hd]
  | meetLC i j pos =>
    obtain ⟨M, C, δ, hM, hC, hn, hδ, -⟩ := ho
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (hO hδ)
    simp [evalStep, hM, hC, hn, hr]
  | meetCC i j pos =>
    obtain ⟨C, D, δ, hC, hD, hn, hδ, -⟩ := ho
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (hO hδ)
    simp [evalStep, hC, hD, hn, hr]

/-- **`eval` refuses exactly at a stage no step can continue**: some prefix of the construction
runs to `mid`, and the next step can produce no object at all over `mid`. -/
theorem eval_eq_none_iff (hO : O.Complete) (prog : List Step) (env : List (Obj K)) :
    eval O prog env = none ↔ ∃ pre s post mid, prog = pre ++ s :: post ∧
      eval O pre env = some mid ∧ ¬ ∃ o, StepOK mid s o := by
  induction prog generalizing env with
  | nil =>
    simp only [eval, reduceCtorEq, false_iff, not_exists, not_and]
    intro pre s post _ h; simp at h
  | cons s ss ih =>
    constructor
    · intro h
      cases ho : evalStep O env s with
      | none =>
        refine ⟨[], s, ss, env, rfl, rfl, fun hs => ?_⟩
        have := (evalStep_isSome_iff hO env s).2 hs
        rw [ho] at this; simp at this
      | some o =>
        rw [eval, ho, Option.bind_some] at h
        obtain ⟨pre, t, post, mid, hp, hm, hn⟩ := (ih _).1 h
        exact ⟨s :: pre, t, post, mid, by rw [hp]; rfl, by rw [eval, ho, Option.bind_some, hm], hn⟩
    · rintro ⟨pre, t, post, mid, hp, hm, hn⟩
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hp
        obtain ⟨h1, -⟩ := hp
        subst h1
        simp only [eval, Option.some.injEq] at hm
        subst hm
        have : evalStep O env s = none := by
          rw [← Option.not_isSome_iff_eq_none, evalStep_isSome_iff hO]; exact hn
        rw [eval, this, Option.bind_none]
      | cons s' pre =>
        simp only [List.cons_append, List.cons.injEq] at hp
        obtain ⟨h1, h2⟩ := hp
        subst h1 h2
        rw [eval] at hm ⊢
        cases ho : evalStep O env s with
        | none => simp
        | some o =>
          rw [ho, Option.bind_some] at hm
          rw [Option.bind_some]
          exact (ih _).2 ⟨pre, t, post, mid, rfl, hm, hn⟩

/-- **For one step, a refusal means that no realization exists in the field.** -/
theorem eval_singleton_eq_none_iff (hO : O.Complete) (s : Step) (env : List (Obj K)) :
    eval O [s] env = none ↔ ¬ ∃ out, Realizes [s] env out := by
  simp only [eval, realizes_cons_iff, realizes_nil_iff]
  have : (∃ out o, StepOK env s o ∧ out = env ++ [o]) ↔ ∃ o, StepOK env s o :=
    ⟨fun ⟨_, o, h, _⟩ => ⟨o, h⟩, fun ⟨o, h⟩ => ⟨_, o, h, rfl⟩⟩
  rw [this, ← evalStep_isSome_iff hO]
  cases evalStep O env s <;> simp

end Compass
