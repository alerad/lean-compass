import Compass.Construction.Basic

/-! Typed authoring for the existing machine. References distinguish operand
kinds, not scope: indices of givens must agree with the supplied environment.
The evaluator still checks indices, degeneracies and existence of roots. -/
namespace Compass

structure PointRef where
  index : Nat
structure LineRef where
  index : Nat
structure CircleRef where
  index : Nat

inductive RootBranch | direct | negated

def RootBranch.flag : RootBranch → Bool
  | .direct => true
  | .negated => false

namespace Build
structure State where
  next : Nat
  steps : Array Step := #[]
end Build

abbrev Build (α : Type) := StateM Build.State α

namespace Build

def compile {α : Type} (givenCount : Nat) (program : Build α) : List Step :=
  (program.run {next := givenCount}).2.steps.toList

private def emit {α : Type} (mk : Nat → α) (s : Step) : Build α := do
  let st ← get
  set (State.mk (st.next + 1) (st.steps.push s))
  return mk st.next

def line (a b : PointRef) := emit LineRef.mk (.line a.index b.index)
def circle (o p : PointRef) := emit CircleRef.mk (.circle o.index p.index)
def compass (o a b : PointRef) := emit CircleRef.mk (.compass o.index a.index b.index)
def meetLL (l m : LineRef) := emit PointRef.mk (.meetLL l.index m.index)
def meetLC (l : LineRef) (c : CircleRef) (b : RootBranch) :=
  emit PointRef.mk (.meetLC l.index c.index b.flag)
def meetCC (c d : CircleRef) (b : RootBranch) :=
  emit PointRef.mk (.meetCC c.index d.index b.flag)

def perpendicularBisector (a b : PointRef) : Build LineRef := do
  let c ← circle a b
  let d ← circle b a
  let p ← meetCC c d .direct
  let q ← meetCC c d .negated
  line p q

def midpoint (a b : PointRef) : Build PointRef := do
  let bisector ← perpendicularBisector a b
  meetLL bisector (← line a b)

end Build
end Compass
