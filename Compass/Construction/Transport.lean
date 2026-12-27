import Compass.Construction.Basic

namespace Compass
variable {K L : Type*} [Field K] [Field L]

/-- Apply a field map to an object. -/
def Obj.map (f : K →+* L) : Obj K → Obj L
  | .pt p => .pt (p.map f)
  | .line M => .line (M.map f)
  | .circle C => .circle (C.map f)

section map
variable (f : K →+* L) (env : List (Obj K)) (i : ℕ)

theorem getPt_map : getPt (env.map (Obj.map f)) i = (getPt env i).map (Point.map f) := by
  unfold getPt; rw [List.getElem?_map]
  cases env[i]? with
  | none => rfl
  | some o => cases o <;> rfl

theorem getLine_map : getLine (env.map (Obj.map f)) i = (getLine env i).map (Line.map f) := by
  unfold getLine; rw [List.getElem?_map]
  cases env[i]? with
  | none => rfl
  | some o => cases o <;> rfl

theorem getCircle_map :
    getCircle (env.map (Obj.map f)) i = (getCircle env i).map (Circle.map f) := by
  unfold getCircle; rw [List.getElem?_map]
  cases env[i]? with
  | none => rfl
  | some o => cases o <;> rfl

end map

theorem StepOK.map (f : K →+* L) {env : List (Obj K)} {s : Step} {o : Obj K}
    (h : StepOK env s o) : StepOK (env.map (Obj.map f)) s (o.map f) := by
  cases s with
  | line i j =>
    obtain ⟨p, q, hp, hq, hne, rfl⟩ := h
    exact ⟨p.map f, q.map f, by simp [getPt_map, hp], by simp [getPt_map, hq],
      by rw [dist2_map]; exact (map_ne_zero f).2 hne, by simp [Obj.map, Line.through_map]⟩
  | circle i j =>
    obtain ⟨c, p, hc, hp, rfl⟩ := h
    exact ⟨c.map f, p.map f, by simp [getPt_map, hc], by simp [getPt_map, hp],
      by simp [Obj.map, Circle.through_map]⟩
  | compass i j k =>
    obtain ⟨c, a, b, hc, ha, hb, rfl⟩ := h
    exact ⟨c.map f, a.map f, b.map f, by simp [getPt_map, hc], by simp [getPt_map, ha],
      by simp [getPt_map, hb], by simp [Obj.map, Circle.compass_map]⟩
  | meetLL i j =>
    obtain ⟨M, N, hM, hN, hd, rfl⟩ := h
    exact ⟨M.map f, N.map f, by simp [getLine_map, hM], by simp [getLine_map, hN],
      by rw [det_map]; exact (map_ne_zero f).2 hd, by simp [Obj.map, meetLL_map]⟩
  | meetLC i j _ =>
    obtain ⟨M, C, δ, hM, hC, hN, hδ, rfl⟩ := h
    exact ⟨M.map f, C.map f, f δ, by simp [getLine_map, hM], by simp [getCircle_map, hC],
      by rw [Line.norm2_map]; exact (map_ne_zero f).2 hN, by rw [disc_map, ← hδ, map_pow],
      by simp [Obj.map, meetLC_map]⟩
  | meetCC i j _ =>
    obtain ⟨C, D, δ, hC, hD, hN, hδ, rfl⟩ := h
    exact ⟨C.map f, D.map f, f δ, by simp [getCircle_map, hC], by simp [getCircle_map, hD],
      by rw [← radAxis_map, Line.norm2_map]; exact (map_ne_zero f).2 hN,
      by rw [discCC_map, ← hδ, map_pow], by simp [Obj.map, meetCC_map]⟩

/-- **Transport.** A field map carries a realization to a realization of the same construction. -/
theorem Realizes.map (f : K →+* L) {prog : List Step} {env out : List (Obj K)}
    (h : Realizes prog env out) : Realizes prog (env.map (Obj.map f)) (out.map (Obj.map f)) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih =>
    refine .cons (hs.map f) ?_
    simpa using ih

end Compass
