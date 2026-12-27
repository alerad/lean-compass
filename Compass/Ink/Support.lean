import Compass.Ink.Basic

namespace Compass
variable {K : Type} [Field K] [LinearOrder K]

theorem line_line_support {M N : Line K} (h : Line.det M N ≠ 0) :
    (Ink.Geometry.line M).support ∩ (Ink.Geometry.line N).support = {meetLL M N} := by
  ext p
  change M.On p ∧ N.On p ↔ p = meetLL M N
  exact ⟨fun ⟨a,b⟩ => eq_meetLL h a b, by
    rintro rfl
    exact ⟨on_meetLL_left h, on_meetLL_right h⟩⟩

theorem line_circle_support {M : Line K} {C : Circle K} (h : M.norm2 ≠ 0) :
    (Ink.Geometry.line M).support ∩ (Ink.Geometry.circle C).support =
      meetLC M C '' {δ | δ ^ 2 = disc M C} := by
  ext p
  change M.On p ∧ C.On p ↔ ∃ δ, δ ^ 2 = disc M C ∧ meetLC M C δ = p
  simpa only [eq_comm] using on_line_circle_iff (C := C) h p

theorem circle_circle_support {C D : Circle K} (h : (radAxis C D).norm2 ≠ 0) :
    (Ink.Geometry.circle C).support ∩ (Ink.Geometry.circle D).support =
      meetCC C D '' {δ | δ ^ 2 = discCC C D} := by
  ext p
  change C.On p ∧ D.On p ↔ ∃ δ, δ ^ 2 = discCC C D ∧ meetCC C D δ = p
  simpa only [eq_comm] using on_circle_circle_iff h p

end Compass
