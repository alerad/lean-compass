module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Basic.Finite.Defs

@[expose] public section
namespace Compass.Motion

/-!
## The Arithmetic of Motion

Five forward steps return to the starting point on a pentagon, but not on a square. A forward step followed by a backward step returns on both. How can we tell whether two sequences of steps agree for every permutation?

For each pair of words we construct one finite cycle on which agreement suffices. This illustrates residual finiteness of the infinite cyclic group ℤ.

A reversible system consists of a set, an origin and a bijection T. A word, or journey, is a finite sequence of steps → and ←, interpreted as T and its inverse. We observe only the endpoint.

The first animation constructs a five-state cycle. Bisect the horizontal diameter to obtain the perpendicular through O and its lower endpoint B. Bisect the left radius AO at M. An arc centred at M through B meets the right radius at P. Five chords of length BP close the pentagon. Each subtends 72° at O; no angle measurement is required.
-/

structure System (X : Type) where
  origin : X
  tick : X ≃ X

inductive Move | go | back
  deriving DecidableEq

open Move
abbrev Journey := List Move
variable {X Y : Type}

def act (C : System X) : Move → X → X
  | go => C.tick
  | back => C.tick.symm

def run (C : System X) (w : Journey) (x : X) := w.foldl (fun p m => act C m p) x

@[simp] theorem cons (C : System X) (m : Move) (w : Journey) (x : X) :
    run C (m :: w) x = run C w (act C m x) := rfl

theorem append (C : System X) (u v : Journey) (x : X) :
    run C (u ++ v) x = run C v (run C u x) := List.foldl_append

/-!
## Cancellation and periodicity

On the pentagon, both → ← and five consecutive forward steps return to B. On the square, only the first word does.

The distinction is between an identity and a property of a particular permutation. A step followed by its inverse fixes every state. Five forward steps fix a state only if its orbit has length one or five.

More generally, to invert a word, reverse the order of its letters and interchange → and ←. We write this inverse as u⁻¹.
-/

def flip : Move → Move | go => back | back => go
def undo (w : Journey) := w.reverse.map flip

theorem cancel (C : System X) (m : Move) (x : X) :
    act C (flip m) (act C m x) = x := by cases m <;> simp [act, flip]

@[simp] theorem undo_twice (w : Journey) : undo (undo w) = w := by
  have h : flip ∘ flip = id := by funext m; cases m <;> rfl
  simp [undo, List.map_reverse, h]

theorem retrace (C : System X) (w : Journey) (x : X) :
    run C (undo w) (run C w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons m w ih =>
    rw [show undo (m :: w) = undo w ++ [flip m] by simp [undo], append, cons C m, ih]
    exact cancel C m x

/-!
## Finite cycles

A clock is a finite reversible system in which every state is reachable from the origin. Its states form a single cycle.

Consider five forward steps. On a cycle of length five the endpoint coincides with the origin. On a cycle of length six it is the last state before the origin.

In general, on a cycle of length n + 1, the first n forward steps visit distinct states other than the origin. This supplies a finite test for any nonempty word consisting entirely of forward steps.
-/

structure Clock (X : Type) extends System X where
  finite : Finite X
  connected : ∀ x, ∃ w : Journey, run toSystem w origin = x

def dial (n : Nat) : System (Fin (n+1)) := ⟨0, finRotate _⟩

theorem before_wrap {n k : Nat} (h : k ≤ n) :
    run (dial n) (List.replicate k go) 0 = ⟨k, Nat.lt_succ_of_le h⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', append, ih (Nat.le_of_succ_le h)]
    exact finRotate_of_lt h

def polygon (n : Nat) : Clock (Fin (n+1)) where
  toSystem := dial n
  finite := Finite.intro (Equiv.refl _)
  connected x := ⟨List.replicate x.val go, before_wrap (Nat.le_of_lt_succ x.isLt)⟩

/-!
## Synchronized cycles

Apply each letter to two clocks simultaneously. Two words have the same endpoint in the product if and only if they have the same endpoint in each factor.

The triangle and square first return together after twelve forward steps. In doing so they visit all twelve pairs of states.

The square and hexagon also return together after twelve steps, but visit only half of the twenty-four pairs. Number the vertices from zero: each step changes both parities, so the two indices always have the same parity.
-/

def sync (A : System X) (B : System Y) : System (X × Y) :=
  ⟨(A.origin, B.origin), Equiv.prodCongr A.tick B.tick⟩

def Same (C : System X) (u v : Journey) := run C u C.origin = run C v C.origin

theorem together (A : System X) (B : System Y) (u v : Journey) :
    Same (sync A B) u v ↔ Same A u v ∧ Same B u v := by
  have pair (w : Journey) (x : X) (y : Y) :
      run (sync A B) w (x,y) = (run A w x, run B w y) := by
    induction w generalizing x y with
    | nil => rfl
    | cons m w ih => cases m <;> exact ih _ _
  unfold Same
  change run _ _ (_, _) = run _ _ (_, _) ↔ _
  rw [pair, pair, Prod.mk.injEq]

/-!
## Reduction of words

To compare u and v, run u followed by v⁻¹. This word returns to the origin precisely when u and v have the same endpoint.

Delete adjacent inverse pairs. Each deletion preserves the action on every state. The reduced word is empty or consists of a single repeated letter: any change of direction would give another inverse pair.

In the example, five forward steps remain. The pentagon cannot distinguish this word from the empty word. Which cycle can?
-/

theorem difference (C : System X) (u v : Journey) :
    Same C u v ↔ run C (u ++ undo v) C.origin = C.origin := by
  unfold Same
  rw [append]
  constructor
  · intro h; rw [h, retrace]
  · intro h
    have t := retrace C (undo v) (run C u C.origin)
    rw [undo_twice, h] at t
    exact t.symm

def push (m : Move) : Journey → Journey
  | [] => [m]
  | a :: w => if a = flip m then w else m :: a :: w

def reduce (w : Journey) := w.foldr push []

theorem sound (C : System X) (w : Journey) (x : X) :
    run C w x = run C (reduce w) x := by
  induction w generalizing x with
  | nil => rfl
  | cons m w ih =>
    rw [cons, ih]
    change _ = run C (push m (reduce w)) x
    cases reduce w with
    | nil => rfl
    | cons a t =>
      by_cases h : a = flip m
      · subst a; simp [push, cancel]
      · simp [push, h]

theorem straight (w : Journey) :
    ∃ m n, reduce w = List.replicate n m := by
  induction w with
  | nil => exact ⟨go, 0, rfl⟩
  | cons a w ih =>
    obtain ⟨m,n,h⟩ := ih
    change ∃ _ _, push a (reduce w) = _
    rw [h]
    cases n with
    | zero => exact ⟨a, 1, rfl⟩
    | succ n =>
      cases a <;> cases m
      · exact ⟨go, n+2, by simp [List.replicate_succ, push, flip]⟩
      · exact ⟨back, n, by simp [List.replicate_succ, push, flip]⟩
      · exact ⟨go, n, by simp [List.replicate_succ, push, flip]⟩
      · exact ⟨back, n+2, by simp [List.replicate_succ, push, flip]⟩

/-!
## A finite test for equality

Theorem. Let r be the length of the reduction of u v⁻¹. Then u and v agree in every reversible system if and only if they agree on the cycle of length r + 1.

Proof. If r = 0, cancellation proves universal agreement. Otherwise the reduced word takes r steps in one direction. It cannot return on a cycle of length r + 1. A backward return would also give a forward return by inversion.

The cycle depends on the pair of words. In the example, five backward steps return on the pentagon but not on the hexagon.
-/

def Separating {I : Type} {S : I → Type} (F : ∀ i, Clock (S i)) :=
  ∀ n : Nat, 0 < n → ∃ i, run (F i).toSystem (List.replicate n go) (F i).origin ≠ (F i).origin

theorem polygons_separate : Separating polygon := by
  intro n hn
  refine ⟨n, ?_⟩
  change run (dial n) _ 0 ≠ 0
  rw [before_wrap (Nat.le_refl n)]
  exact fun h => (Nat.ne_of_gt hn) (congrArg Fin.val h)

def Agree (u v : Journey) := ∀ {Z : Type} (C : System Z), Same C u v

theorem complete {I : Type} {S : I → Type} {F : ∀ i, Clock (S i)}
    (sep : Separating F) (u v : Journey) :
    (∀ i, Same (F i).toSystem u v) ↔ Agree u v := by
  refine ⟨fun h => ?_, fun h i => h _⟩
  obtain ⟨m,n,e⟩ := straight (u ++ undo v)
  have loop (i : I) := (difference _ _ _).mp (h i)
  simp only [sound _ (u ++ undo v), e] at loop
  cases n with
  | zero =>
    intro Z C
    rw [difference, sound, e]
    rfl
  | succ k =>
    obtain ⟨i, hi⟩ := sep (k+1) (Nat.succ_pos k)
    exfalso
    apply hi
    specialize loop i
    cases m with
    | go => exact loop
    | back =>
      have t := retrace (F i).toSystem (List.replicate (k+1) back) (F i).origin
      rw [loop] at t
      simpa [undo, flip] using t

/-- One finite test, chosen from the words alone. The parameter of
`dial` counts states other than the origin. -/
theorem finite_test (u v : Journey) :
    Same (dial (reduce (u ++ undo v)).length) u v ↔ Agree u v := by
  refine ⟨fun h => ?_, fun h => h _⟩
  rw [difference, sound] at h
  obtain ⟨m,n,e⟩ := straight (u ++ undo v)
  rw [e, List.length_replicate] at h
  have f : run (dial n) (List.replicate n go) 0 = 0 := by
    cases m with
    | go => exact h
    | back =>
      have t := retrace (dial n) (List.replicate n back) (dial n).origin
      rw [h] at t
      simpa [undo, flip, dial] using t
  rw [before_wrap (Nat.le_refl n)] at f
  have z : n = 0 := congrArg Fin.val f
  intro Z C
  rw [difference, sound, e, z]
  rfl

/-!
## Substitution on the quotient

Identify two words when their endpoints agree on every finite cycle. By the preceding theorem, this is precisely agreement in every reversible system.

Concatenation defines addition on the resulting classes. For multiplication, substitute v for each → in u and v⁻¹ for each ←. For example, substituting three backward steps into two backward steps gives six forward steps.

Why is this independent of representatives? Each word v acts as a bijection, so it can serve as the new generator. Equivalent words induce the same bijection since any state can be chosen as the origin.
-/

def substitute (u v : Journey) := u.flatMap fun m => if m = go then v else undo v

def button (C : System X) (v : Journey) : System X where
  origin := C.origin
  tick := ⟨run C v, run C (undo v), retrace C v, by
    intro x
    simpa using retrace C (undo v) x⟩

theorem play (C : System X) (u v : Journey) (x : X) :
    run C (substitute u v) x = run (button C v) u x := by
  induction u generalizing x with
  | nil => rfl
  | cons m w ih =>
    unfold substitute at *
    rw [List.flatMap_cons, append, ih]
    cases m <;> rfl

theorem replace_trip {u u' v v' : Journey} (hu : Agree u u') (hv : Agree v v') :
    Agree (substitute u v) (substitute u' v') := by
  intro Z C
  unfold Same
  rw [play, play]
  have e : button C v = button C v' := by
    have t : (button C v).tick = (button C v').tick :=
      Equiv.ext fun x => hv { C with origin := x }
    exact congrArg (System.mk C.origin) t
  rw [e]
  exact hu (button C v')

def observations : Setoid Journey where
  r u v := ∀ n, Same (dial n) u v
  iseqv := ⟨fun _ _ => rfl, fun h n => (h n).symm, fun h k n => (h n).trans (k n)⟩

def Number := Quotient observations

theorem agree_iff (u v : Journey) : observations.r u v ↔ Agree u v :=
  complete polygons_separate u v

def number (w : Journey) : Number := Quotient.mk observations w

def join : Number → Number → Number := Quotient.lift₂ (fun u v => number (u ++ v)) (by
  intro a b c d h k
  apply Quotient.sound
  apply (agree_iff _ _).mpr
  intro Z C
  unfold Same
  rw [append, append, show run C a _ = run C c _ from (agree_iff _ _).mp h C]
  exact (agree_iff _ _).mp k { C with origin := run C c C.origin })

def multiply : Number → Number → Number := Quotient.lift₂
  (fun u v => number (substitute u v)) (by
    intro a b c d h k
    exact Quotient.sound ((agree_iff _ _).mpr
      (replace_trip ((agree_iff _ _).mp h) ((agree_iff _ _).mp k))))

end Compass.Motion
