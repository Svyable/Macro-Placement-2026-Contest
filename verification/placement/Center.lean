/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

/-! Exact center-coordinate rectangle certificates. All coordinates share one grid.
The center fields store twice the center. Width and height store full lengths.
Touching boundaries are permitted. -/

@[expose] public section

namespace Center

structure Box where
  cx : Nat
  cy : Nat
  w : Nat
  h : Nat

def inside (W H : Nat) (a : Box) : Prop :=
  0 < a.w ∧ 0 < a.h ∧ a.w ≤ a.cx ∧ a.cx + a.w ≤ 2*W ∧
    a.h ≤ a.cy ∧ a.cy + a.h ≤ 2*H

instance (W H : Nat) (a : Box) : Decidable (inside W H a) := by
  unfold inside
  infer_instance

/-- Both overlap depths are strictly positive. -/
def overlaps (a b : Box) : Prop :=
  a.cx - b.cx + (b.cx - a.cx) < a.w + b.w ∧
  a.cy - b.cy + (b.cy - a.cy) < a.h + b.h

instance (a b : Box) : Decidable (overlaps a b) := by
  unfold overlaps
  infer_instance

/-- Precedence on doubled lower-left coordinates. -/
def separate (a b : Box) : Prop :=
  a.cx - a.w + 2*a.w ≤ b.cx - b.w ∨ b.cx - b.w + 2*b.w ≤ a.cx - a.w ∨
  a.cy - a.h + 2*a.h ≤ b.cy - b.h ∨ b.cy - b.h + 2*b.h ≤ a.cy - a.h

theorem disjoint_iff {W H : Nat} {a b : Box} (ha : inside W H a) (hb : inside W H b) :
    ¬ overlaps a b ↔ separate a b := by
  unfold inside at ha hb
  unfold overlaps separate
  omega

/-- Check every unordered pair once, by occurrence rather than by box value. -/
def check (W H : Nat) : List Box → Bool
  | [] => true
  | a :: xs => decide (inside W H a) && xs.all (fun b => !decide (overlaps a b)) && check W H xs

theorem check_iff (W H : Nat) (xs : List Box) :
    check W H xs = true ↔ (∀ a ∈ xs, inside W H a) ∧ xs.Pairwise separate := by
  induction xs with
  | nil => simp [check]
  | cons a xs ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, ih, List.forall_mem_cons, List.pairwise_cons]
    constructor
    · rintro ⟨⟨ha, dis⟩, ins, pair⟩
      exact ⟨⟨ha, ins⟩, (fun b hb => (disjoint_iff ha (ins b hb)).mp (dis b hb)), pair⟩
    · rintro ⟨⟨ha, ins⟩, dis, pair⟩
      exact ⟨⟨ha, fun b hb => (disjoint_iff ha (ins b hb)).mpr (dis b hb)⟩, ins, pair⟩

example : check 3 1 [⟨1,1,1,1⟩, ⟨4,1,2,1⟩] = true := by decide
example : check 3 1 [⟨1,1,1,1⟩, ⟨1,1,1,1⟩] = false := by decide
example : check 3 1 [⟨0,1,1,1⟩] = false := by decide

end Center
