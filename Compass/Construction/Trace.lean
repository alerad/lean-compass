import Compass.Construction.Complete

namespace Compass

/-- Operand positions in order, including repeats (e.g. compass 3 3 6). -/
def Step.inputs : Step → List Nat
  | .line i j | .circle i j | .meetLL i j | .meetLC i j _ | .meetCC i j _ => [i,j]
  | .compass i j k => [i,j,k]

variable {K : Type*} [Field K] {prog : List Step} {env out : List (Obj K)}

theorem Realizes.take (h : Realizes prog env out) (n : Nat) :
    Realizes (prog.take n) env (out.take (env.length + n)) := by
  induction h generalizing n with
  | nil => simp
  | @cons s ss env out o ok _ ih =>
    cases n with
    | zero =>
      have h := ih 0
      simp at h
      simp only [List.take_zero, realizes_nil_iff, Nat.add_zero]
      calc
        _ = (out.take (env.length + 1)).take env.length := by rw [List.take_take, Nat.min_eq_left (by omega)]
        _ = env := by rw [h]; simp
    | succ n =>
      apply Realizes.cons ok
      simpa [Nat.add_assoc, Nat.add_comm 1 n] using ih n

variable [DecidableEq K]

/-- A maximal evaluated prefix. Refusal concerns this oracle and this path only. -/
structure RunTrace (O : SqrtOracle K) (program : List Step) (givens : List (Obj K)) where
  done : List Step
  rest : List Step
  objects : List (Obj K)
  split : program = done ++ rest
  ran : eval O done givens = some objects
  stopped : ∀ s ss, rest = s :: ss → evalStep O objects s = none

def evalTrace (O : SqrtOracle K) : (p : List Step) → (g : List (Obj K)) → RunTrace O p g
  | [], g => ⟨[], [], g, rfl, rfl, by simp⟩
  | s :: ss, g =>
    match h : evalStep O g s with
    | none => ⟨[], s :: ss, g, rfl, rfl, by simp [h]⟩
    | some o =>
      let t := evalTrace O ss (g ++ [o])
      ⟨s :: t.done, t.rest, t.objects, congrArg (s :: ·) t.split,
        by simp [eval, h, t.ran], t.stopped⟩

namespace RunTrace
variable {O : SqrtOracle K} (t : RunTrace O prog env)

theorem realizes : Realizes t.done env t.objects := eval_sound O t.ran

theorem length_eq : t.objects.length = env.length + t.done.length := t.realizes.length_eq

private theorem append_eval (a b : List Step) (g : List (Obj K)) :
    eval O (a ++ b) g = (eval O a g).bind (eval O b) := by
  induction a generalizing g with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.cons_append, eval, Option.bind_assoc]
    exact congrArg (Option.bind (evalStep O g s)) (funext fun o => ih (g ++ [o]))

theorem complete_iff : t.rest = [] ↔ (eval O prog env).isSome := by
  have e : eval O prog env = eval O t.rest t.objects := by
    calc
      _ = eval O (t.done ++ t.rest) env := congrArg (fun p => eval O p env) t.split
      _ = _ := by rw [append_eval, t.ran]; rfl
  rw [e]
  cases h : t.rest with
  | nil => simp [eval]
  | cons s ss => simp [eval, t.stopped s ss h]

theorem no_next_of_complete (hO : O.Complete) {s : Step} {ss : List Step}
    (h : t.rest = s :: ss) : ¬ ∃ o, StepOK t.objects s o := by
  rw [← evalStep_isSome_iff hO, t.stopped s ss h]
  simp

end RunTrace
end Compass
