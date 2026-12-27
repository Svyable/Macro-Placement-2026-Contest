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

namespace Center

def size (a : Box) := (a.w, a.h)

/-- Reference search on the doubled center grid for a fixed orientation. -/
def positions (W H : Nat) (s : Nat × Nat) : List Box :=
  (List.range (2*W+1)).flatMap fun x =>
    (List.range (2*H+1)).map fun y => ⟨x,y,s.1,s.2⟩

theorem positions_iff {W H : Nat} {a : Box} (ha : inside W H a) (s : Nat × Nat) :
    a ∈ positions W H s ↔ size a = s := by
  cases a
  rename_i cx cy w h
  cases s
  simp [positions, size]
  unfold inside at ha
  simp only at ha
  constructor
  · rintro ⟨_, _, _, _, rfl, rfl, h, k⟩
    exact ⟨h.symm, k.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨cx, by omega, cy, by omega, rfl, rfl, rfl, rfl⟩

/-- Discard illegal suffixes before placing the next box. -/
def layouts (W H : Nat) : List (Nat × Nat) → List (List Box)
  | [] => [[]]
  | s :: ss => ((layouts W H ss).flatMap fun bs =>
      (positions W H s).map fun a => a :: bs).filter (check W H)

theorem layouts_iff (W H : Nat) (ss : List (Nat × Nat)) (bs : List Box) :
    bs ∈ layouts W H ss ↔ bs.map size = ss ∧ check W H bs = true := by
  induction ss generalizing bs with
  | nil => cases bs <;> simp [layouts, check]
  | cons s ss ih =>
    cases bs with
    | nil => simp [layouts]
    | cons a bs =>
      simp only [layouts, List.mem_filter, List.mem_flatMap, List.mem_map,
        List.cons.injEq, List.map_cons]
      constructor
      · rintro ⟨⟨_, hbs, _, ha, rfl, rfl⟩, hc⟩
        have ins := ((check_iff _ _ _).mp hc).1 _ List.mem_cons_self
        exact ⟨⟨(positions_iff ins _).mp ha, ((ih _).mp hbs).1⟩, hc⟩
      · rintro ⟨⟨hs, hss⟩, hc⟩
        have ins := ((check_iff _ _ _).mp hc).1 _ List.mem_cons_self
        have tail := (Bool.and_eq_true _ _).mp hc
        exact ⟨⟨bs, (ih _).mpr ⟨hss, tail.2⟩, a, (positions_iff ins _).mpr hs, rfl, rfl⟩, hc⟩

def solve (W H : Nat) (ss : List (Nat × Nat)) := (layouts W H ss).head?

theorem solve_none (W H : Nat) (ss : List (Nat × Nat)) :
    solve W H ss = none ↔ ¬ ∃ bs, bs.map size = ss ∧ check W H bs = true := by
  simp only [solve, List.head?_eq_none_iff, ← layouts_iff]
  cases layouts W H ss <;> simp

theorem solve_sound {W H : Nat} {ss : List (Nat × Nat)} {bs : List Box}
    (h : solve W H ss = some bs) :
    bs.map size = ss ∧ (∀ a ∈ bs, inside W H a) ∧ bs.Pairwise separate := by
  rw [← check_iff, ← layouts_iff]
  exact List.mem_of_mem_head? h

end Center
