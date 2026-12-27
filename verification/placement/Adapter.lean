import Center
import Cslib.Foundations.Relation.RelatesInSteps

namespace Center

/-- A chain of horizontally ordered boxes consumes at least its number of edges
in full grid units of horizontal displacement. -/
def beforeX (a b : Box) : Prop :=
  0 < a.w ∧ 0 < b.w ∧ a.cx + a.w + b.w ≤ b.cx

theorem horizontal_span {a b : Box} {n : Nat}
    (h : Relation.RelatesInSteps beforeX a b n) : a.cx + 2*n ≤ b.cx := by
  induction h with
  | refl => simp
  | tail _ _ _ _ _ e ih =>
    unfold beforeX at e
    omega

/-- The endpoints contribute at least half a unit each. -/
theorem horizontal_bound {a b : Box} {W H n : Nat}
    (ha : inside W H a) (hb : inside W H b)
    (h : Relation.RelatesInSteps beforeX a b n) : n < W := by
  have := horizontal_span h
  unfold inside at ha hb
  omega
end Center
