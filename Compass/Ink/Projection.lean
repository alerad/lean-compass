import Compass.Fields
import Ink.Figure

namespace Compass

abbrev quadProjection {K : Type} [Field K] (base : Ink.Projection K) (d : K)
    (root : ℚ) : Ink.Projection (QuadraticAlgebra K d 0) :=
  ⟨fun z => base.approx z.re + base.approx z.im * root⟩

abbrev goldenObserver : Ink.Projection Q5 :=
  quadProjection (K := ℚ) inferInstance 5 (Ink.Camera.sqrtQ 5)
abbrev pentObserver : Ink.Projection F :=
  quadProjection goldenObserver S2 (Ink.Camera.sqrtQ (goldenObserver.approx S2))
instance : Ink.Projection Q5 := goldenObserver
instance : Ink.Projection F := pentObserver

abbrev goldenConjugateObserver := goldenObserver.precomp Q5.conj
abbrev pentTwinObserver := pentObserver.precomp Pent.tau

theorem twin_projection (d : Ink.Figure F Nat) :
    ((d.mapScalars Pent.tau).seenFrom pentObserver).projected =
      (d.seenFrom pentTwinObserver).projected :=
  Ink.Figure.projected_mapScalars d Pent.tau pentObserver

/-- Inspector strings are computed before projection. -/
def exactQ5 (z : Q5) : String :=
  if z.im = 0 then toString z.re else s!"({z.re} + ({z.im})√5)"

def exactF (z : F) : String :=
  if z.im = 0 then exactQ5 z.re else s!"{exactQ5 z.re} + ({exactQ5 z.im}) sin(36°)"

end Compass
