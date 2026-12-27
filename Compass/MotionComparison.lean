module

public import Compass.Motion
public import Mathlib.Algebra.Ring.Int.Defs

@[expose] public section
namespace Compass.Motion
open Move

/-!
## Comparison with the integers

Assign to each word its displacement: the number of forward steps minus the number of backward steps. Equal classes have equal displacement, as we see by taking the successor map on ℤ.

Conversely, if u and v have equal displacement, then u v⁻¹ has displacement zero. Reduction preserves displacement, and a nonempty reduced word has strictly positive or strictly negative displacement. Hence the reduction is empty.

Every integer occurs. Displacement therefore gives a bijection from the quotient to ℤ, carrying concatenation to addition and substitution to multiplication.
-/

def line : System ℤ := ⟨0, ⟨(· + 1), (· - 1), fun x => by simp, fun x => by simp⟩⟩
def label (w : Journey) := run line w 0

theorem shift (w : Journey) (x : ℤ) : run line w x = x + label w := by
  induction w generalizing x with
  | nil => exact (add_zero _).symm
  | cons m w ih =>
    unfold label
    rw [cons, cons, ih, ih (act line m 0)]
    cases m <;> simp [act, line, sub_eq_add_neg, add_assoc]

theorem joined (u v : Journey) : label (u ++ v) = label u + label v := by
  unfold label
  rw [append, shift v]
  rfl

theorem undone (w : Journey) : label (undo w) = -label w := by
  have h := retrace line w 0
  rw [shift (undo w)] at h
  exact neg_eq_of_add_eq_zero_right h |>.symm

theorem repeated (m : Move) (n : Nat) :
    label (List.replicate n m) = if m = go then (n : ℤ) else -(n : ℤ) := by
  induction n with
  | zero => cases m <;> rfl
  | succ n ih =>
    rw [List.replicate_succ', joined, ih]
    cases m <;> simp [show label [go] = 1 from rfl, show label [back] = -1 from rfl,
      add_comm]

theorem faithful (u v : Journey) : label u = label v ↔ Agree u v := by
  refine ⟨fun h => ?_, fun h => h line⟩
  obtain ⟨m,n,e⟩ := straight (u ++ undo v)
  have t : label (reduce (u ++ undo v)) = 0 := by
    rw [show label (reduce (u ++ undo v)) = label (u ++ undo v) from
      (sound line _ 0).symm, joined, undone, h, add_neg_cancel]
  rw [e, repeated] at t
  have hn : n = 0 := by cases m <;> simpa using t
  intro Z C
  rw [difference, sound, e, hn]
  rfl

def readout : Number → ℤ := Quotient.lift label fun u v h =>
  (faithful u v).mpr ((agree_iff u v).mp h)

noncomputable def equivInt : Number ≃ ℤ := Equiv.ofBijective readout (by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro u v h
    exact Quotient.sound ((agree_iff u v).mpr ((faithful u v).mp h))
  · intro z
    cases z with
    | ofNat n => exact ⟨number (List.replicate n go), repeated go n⟩
    | negSucc n => exact ⟨number (List.replicate (n+1) back), repeated back (n+1)⟩)

theorem read_join (x y : Number) : equivInt (join x y) = equivInt x + equivInt y :=
  Quotient.inductionOn₂ x y joined

theorem read_multiply (x y : Number) :
    equivInt (multiply x y) = equivInt x * equivInt y := by
  refine Quotient.inductionOn₂ x y ?_
  intro u v
  change label (substitute u v) = label u * label v
  induction u with
  | nil => exact (zero_mul _).symm
  | cons m u ih =>
    rw [show m :: u = [m] ++ u from rfl, joined, add_mul,
      show substitute ([m] ++ u) v = substitute [m] v ++ substitute u v by simp [substitute],
      joined, ih]
    cases m <;> simp [substitute, undone, show label [go] = 1 from rfl,
      show label [back] = -1 from rfl]

end Compass.Motion
