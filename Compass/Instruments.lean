import Compass.Plane
import Ink.Motion.Basic
import Ink.Geometry.Arc

/-! Instrument constraints are not drawing commands. In particular, fixed
opening implies incidence, not coverage of an entire circle. -/
namespace Compass
variable {K T : Type}

structure CompassPose (K : Type) where
  needle : Point K
  pencil : Point K

structure StraightedgePose (K : Type) where
  a : Point K
  b : Point K

variable [Field K]

def CompassPose.openingSq (c : CompassPose K) := dist2 c.needle c.pencil
def CompassPose.circle (c : CompassPose K) := Circle.through c.needle c.pencil

theorem CompassPose.pencil_on_circle (c : CompassPose K) : c.circle.On c.pencil :=
  Circle.on_through _ _

def StraightedgePose.line (r : StraightedgePose K) := Line.through r.a r.b

def StraightedgePose.guides (r : StraightedgePose K) (p : Ink.Motion T (Point K)) :=
  r.a ≠ r.b ∧ Ink.Motion.Always p r.line.On

def FixedNeedle (m : Ink.Motion T (CompassPose K)) (o : Point K) :=
  Ink.Motion.Always m fun c => c.needle = o

def ConstantOpening (m : Ink.Motion T (CompassPose K)) (r2 : K) :=
  Ink.Motion.Always m fun c => c.openingSq = r2

def CompassSwing (m : Ink.Motion T (CompassPose K)) (o : Point K) (r2 : K) :=
  FixedNeedle m o ∧ ConstantOpening m r2

def pencilLocus (m : Ink.Motion T (CompassPose K)) :=
  Ink.Motion.swept m fun c => ({c.pencil} : Set (Point K))

variable {m : Ink.Motion T (CompassPose K)} {o : Point K} {r2 : K}

theorem CompassSwing.pencil_on_circle (h : CompassSwing m o r2) (t : T) :
    (Circle.mk o r2).On (m t).pencil := by
  change dist2 o (m t).pencil = r2
  rw [← h.1 t]
  exact h.2 t

theorem CompassSwing.pencilLocus_subset_circle (h : CompassSwing m o r2) :
    pencilLocus m ⊆ (Circle.mk o r2).locus :=
  Set.iUnion_subset fun t => Set.singleton_subset_iff.mpr (h.pencil_on_circle t)

end Compass
