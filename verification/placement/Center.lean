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

namespace Center

abbrev Arc := Nat × Nat

/-- Process the tail first. A destination may never feed an already processed arc. -/
def ordered : List Arc → Bool
  | [] => true
  | e :: es => e.1 != e.2 && es.all (fun f => f.1 != e.2) && ordered es

def respects (w : Nat → Nat) (es : List Arc) (p : Nat → Nat) : Prop :=
  ∀ e ∈ es, p e.1 + w e.1 ≤ p e.2

def lookup : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (k,v) :: rest, i => if i = k then v else lookup rest i

/-- Materialize one entry per arc so predecessor queries share their results. -/
def table (w : Nat → Nat) : List Arc → List (Nat × Nat)
  | [] => []
  | e :: es =>
    let t := table w es
    (e.2, max (lookup t e.2) (lookup t e.1 + w e.1)) :: t

theorem table_length (w : Nat → Nat) (es : List Arc) : (table w es).length = es.length := by
  induction es <;> simp_all [table]

def compact (w : Nat → Nat) (es : List Arc) := lookup (table w es)

theorem relax (w : Nat → Nat) (e : Arc) (es : List Arc) :
    compact w (e :: es) = fun i => if i = e.2 then
      max (compact w es e.2) (compact w es e.1 + w e.1) else compact w es i := by
  funext i
  simp only [compact, table, lookup]

theorem compact_le {w p : Nat → Nat} {es : List Arc} (h : respects w es p) :
    ∀ i, compact w es i ≤ p i := by
  induction es with
  | nil => exact fun _ => Nat.zero_le _
  | cons e es ih =>
    have ht := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    have he := h e List.mem_cons_self
    intro i
    rw [relax]
    dsimp only
    split
    · subst i
      have := ht e.1
      have := ht e.2
      omega
    · exact ht i

theorem compact_respects (w : Nat → Nat) {es : List Arc} (h : ordered es = true) :
    respects w es (compact w es) := by
  induction es with
  | nil => simp [respects]
  | cons e es ih =>
    simp [ordered] at h
    intro f hf
    rw [relax]
    rcases List.mem_cons.mp hf with eq | mem
    · subst f
      simp [h.1.1]; omega
    · have prev := ih h.2 f mem
      simp only [ite_eq_right (h.1.2 f.1 f.2 mem)]
      split
      · next eq => rw [eq] at prev; omega
      · exact prev

/-- Even a single overflow precludes every realization of the fixed arcs. -/
theorem fits_iff (w : Nat → Nat) {es : List Arc} (h : ordered es = true)
    (ids : List Nat) (limit : Nat) :
    (∀ i ∈ ids, compact w es i + w i ≤ limit) ↔
      ∃ p, respects w es p ∧ ∀ i ∈ ids, p i + w i ≤ limit := by
  constructor
  · exact fun ok => ⟨_, compact_respects w h, ok⟩
  · rintro ⟨p,hp,ok⟩ i hi
    exact Nat.le_trans (Nat.add_le_add_right (compact_le hp i) _) (ok i hi)

def place (w h : Nat → Nat) (xs ys : List Arc) (i : Nat) : Box :=
  ⟨2 * compact w xs i + w i, 2 * compact h ys i + h i, w i, h i⟩

/-- Each pair needs one direction on one axis. -/
theorem place_separate (w h : Nat → Nat) {xs ys : List Arc}
    (hx : ordered xs = true) (hy : ordered ys = true) (i j : Nat)
    (edge : (i,j) ∈ xs ∨ (j,i) ∈ xs ∨ (i,j) ∈ ys ∨ (j,i) ∈ ys) :
    separate (place w h xs ys i) (place w h xs ys j) := by
  unfold separate place
  dsimp only
  rcases edge with e | e | e | e
  · have := compact_respects w hx _ e; dsimp only at this; omega
  · have := compact_respects w hx _ e; dsimp only at this; omega
  · have := compact_respects h hy _ e; dsimp only at this; omega
  · have := compact_respects h hy _ e; dsimp only at this; omega

end Center

namespace Center

/-- Number of table entries inspected by lookup. -/
def probes : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (k,_) :: rest, i => if i = k then 1 else probes rest i + 1

theorem probes_le (t : List (Nat × Nat)) (i : Nat) : probes t i ≤ t.length := by
  induction t with
  | nil => simp [probes]
  | cons a t ih => simp only [probes, List.length_cons]; split <;> omega

def buildProbes (w : Nat → Nat) : List Arc → Nat
  | [] => 0
  | e :: es => buildProbes w es + probes (table w es) e.1 + probes (table w es) e.2

/-- Two lookups per relaxation give at most E(E-1) table inspections. -/
theorem quadratic (w : Nat → Nat) (es : List Arc) :
    buildProbes w es + es.length ≤ es.length * es.length := by
  induction es with
  | nil => simp [buildProbes]
  | cons e es ih =>
    have a := probes_le (table w es) e.1
    have b := probes_le (table w es) e.2
    rw [table_length] at a b
    rw [buildProbes, List.length_cons, Nat.mul_succ, Nat.succ_mul]
    omega

end Center

namespace Center

def feasible (w : Nat → Nat) (ids : List Nat) (limit : Nat) (es : List Arc) : Prop :=
  ∃ p, respects w es p ∧ ∀ i ∈ ids, p i + w i ≤ limit

/-- Either a lower bound overflows, or every source has a strictly earlier source. -/
def blocked (w : Nat → Nat) (ids : List Nat) (limit : Nat) (es : List Arc) : Bool :=
  let t := table w es
  ids.any (fun i => decide (limit < lookup t i + w i)) ||
    (!es.isEmpty && es.all fun e => es.any fun f => f.2 == e.1 && decide (0 < w f.1))

theorem blocked_sound {w ids limit es} (bad : blocked w ids limit es = true) :
    ¬ feasible w ids limit es := by
  rintro ⟨p,hp,bound⟩
  simp only [blocked, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq,
    Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at bad
  rcases bad with ⟨i,hi,over⟩ | ⟨ne,pred⟩
  · change limit < compact w es i + w i at over
    have := compact_le hp i
    have := bound i hi
    omega
  · have aux (n : Nat) : ∀ e ∈ es, p e.1 < n → False := by
      induction n with
      | zero => intro e _ h; omega
      | succ n ih =>
        intro e he hn
        obtain ⟨f,hf,eq,pos⟩ := pred e he
        have step := hp f hf
        rw [eq] at step
        exact ih f hf (by omega)
    cases es with
    | nil => contradiction
    | cons a _ => exact aux _ a List.mem_cons_self (Nat.lt_succ_self _)

/-- Supply a feasible coordinate vector after removing each distinct orientation. -/
def conflict (w : Nat → Nat) (ids : List Nat) (limit : Nat) (es : List Arc)
    (repair : Arc → Nat → Nat) : Bool :=
  blocked w ids limit es && es.all fun e =>
    let p := repair e
    ids.all (fun i => decide (p i + w i ≤ limit)) &&
      es.all fun f => f == e || decide (p f.1 + w f.1 ≤ p f.2)

/-- Every extension fails, and every proper subset succeeds. -/
theorem conflict_spec {w ids limit es repair} (ok : conflict w ids limit es repair = true) :
    (∀ branch, es ⊆ branch → ¬ feasible w ids limit branch) ∧
    ∀ sub, sub ⊆ es → (∃ e ∈ es, e ∉ sub) → feasible w ids limit sub := by
  simp only [conflict, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq] at ok
  constructor
  · rintro branch hb ⟨p,hp,hlim⟩
    exact blocked_sound ok.1 ⟨p, fun e he => hp e (hb he), hlim⟩
  · rintro sub hs ⟨e,he,miss⟩
    obtain ⟨fits,edges⟩ := ok.2 e he
    refine ⟨repair e, ?_, fits⟩
    intro f hf
    rcases edges f (hs hf) with eq | le
    · subst f; contradiction
    · exact le

/-- Prune branches containing a learned conflict without losing a feasible candidate. -/
theorem keep_iff {w ids limit es repair} (ok : conflict w ids limit es repair = true)
    (branches : List (List Arc)) (b : List Arc) (hb : feasible w ids limit b) :
    b ∈ branches.filter (fun s => !(es.all fun e => s.contains e)) ↔ b ∈ branches := by
  have missing : ¬ es ⊆ b := fun h => (conflict_spec ok).1 b h hb
  rw [List.mem_filter]
  have h : (es.all fun e => b.contains e) = false := by
    apply Bool.eq_false_iff.mpr
    intro hall
    exact missing (fun _ he => List.contains_iff_mem.mp (List.all_eq_true.mp hall _ he))
  rw [h]; simp

end Center

namespace Center

abbrev Database := List (List Arc)

def hit (db : Database) (xs : List Arc) : Bool :=
  db.any fun c => c.all fun e => xs.contains e

theorem jump {w ids L} {db : Database} (valid : ∀ c ∈ db, blocked w ids L c = true)
    {trail : List Arc} (h : hit db trail = true) (later : List Arc) :
    ¬ feasible w ids L (later ++ trail) := by
  obtain ⟨c,hc,sub⟩ := List.any_eq_true.mp h
  rintro ⟨p,hp,b⟩
  apply blocked_sound (valid c hc)
  exact ⟨p, fun e he => hp e (List.mem_append_right _
    (List.contains_iff_mem.mp (List.all_eq_true.mp sub e he))), b⟩

/-- Close a subtree immediately on a learned conflict, otherwise split four ways. -/
def closed (dx dy : Database) : List Arc → List Arc → List Arc → Bool
  | [], xs, ys => hit dx xs || hit dy ys
  | e :: rest, xs, ys =>
    hit dx xs || hit dy ys ||
      (closed dx dy rest (e::xs) ys && closed dx dy rest (e.swap::xs) ys &&
       closed dx dy rest xs (e::ys) && closed dx dy rest xs (e.swap::ys))

def before (w p : Nat → Nat) (e : Arc) := p e.1 + w e.1 ≤ p e.2

/-- Completeness relative to any sound database. A feasible layout always
leaves an open leaf, even if earlier decisions were skipped by backjumping. -/
theorem open_of_layout {w h ids W H dx dy}
    (vx : ∀ c ∈ dx, blocked w ids W c = true)
    (vy : ∀ c ∈ dy, blocked h ids H c = true)
    {p q : Nat → Nat} (bx : ∀ i ∈ ids, p i + w i ≤ W)
    (byy : ∀ i ∈ ids, q i + h i ≤ H)
    (pairs xs ys : List Arc) (ax : respects w xs p) (ay : respects h ys q)
    (sep : ∀ e ∈ pairs, before w p e ∨ before w p e.swap ∨
      before h q e ∨ before h q e.swap) :
    closed dx dy pairs xs ys = false := by
  induction pairs generalizing xs ys with
  | nil =>
    have fx : hit dx xs = false := Bool.eq_false_iff.mpr fun z =>
      jump vx z [] ⟨p,ax,bx⟩
    have fy : hit dy ys = false := Bool.eq_false_iff.mpr fun z =>
      jump vy z [] ⟨q,ay,byy⟩
    simp [closed,fx,fy]
  | cons e rest ih =>
    have fx : hit dx xs = false := Bool.eq_false_iff.mpr fun z =>
      jump vx z [] ⟨p,ax,bx⟩
    have fy : hit dy ys = false := Bool.eq_false_iff.mpr fun z =>
      jump vy z [] ⟨q,ay,byy⟩
    have tail := fun f hf => sep f (List.mem_cons_of_mem _ hf)
    have extend {a b : Nat → Nat} {es : List Arc} {u : Arc}
        (ok : respects a es b) (lt : before a b u) : respects a (u::es) b := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | mem
      · exact lt
      · exact ok v mem
    rw [closed, fx, fy]
    rcases sep e List.mem_cons_self with s | s | s | s
    · simp [ih _ _ (extend ax s) ay tail]
    · simp [ih _ _ (extend ax s) ay tail]
    · simp [ih _ _ ax (extend ay s) tail]
    · simp [ih _ _ ax (extend ay s) tail]

end Center

namespace Center

def mirror (L : Nat) (w p : Nat → Nat) (i : Nat) := L - (p i + w i)

theorem reversed {L w p} {e : Arc} (h : before w p e) (bound : p e.2 + w e.2 ≤ L) :
    before w (mirror L w p) e.swap := by
  unfold before at *
  simp only [mirror,Prod.fst_swap,Prod.snd_swap]
  omega

def reduced (dx dy : Database) : List Arc → Bool
  | [] => closed dx dy [] [] []
  | e::es => closed dx dy es [e] [] && closed dx dy es [] [e]

def packing (w h : Nat → Nat) (ids : List Nat) (pairs : List Arc) (W H : Nat) :=
  ∃ p q : Nat → Nat, (∀ i ∈ ids, p i + w i ≤ W) ∧ (∀ i ∈ ids, q i + h i ≤ H) ∧
    ∀ e ∈ pairs, before w p e ∨ before w p e.swap ∨ before h q e ∨ before h q e.swap

/-- A half turn reverses both axes. Only two first-pair branches are needed. -/
theorem reduced_sound {w h ids W H dx dy pairs}
    (vx : ∀ c ∈ dx, blocked w ids W c = true)
    (vy : ∀ c ∈ dy, blocked h ids H c = true)
    (domain : ∀ e ∈ pairs, e.1 ∈ ids ∧ e.2 ∈ ids)
    (done : reduced dx dy pairs = true) : ¬ packing w h ids pairs W H := by
  rintro ⟨p,q,bx,byy,sep⟩
  have empty (a b : Nat → Nat) : respects a [] b := by simp [respects]
  cases pairs with
  | nil =>
    have := open_of_layout vx vy bx byy [] [] [] (empty _ _) (empty _ _) sep
    simp [reduced,this] at done
  | cons e es =>
    have one {a b : Nat → Nat} (lt : before a b e) : respects a [e] b := by
      intro u hu
      rw [List.mem_singleton.mp hu]
      exact lt
    have mx (i) (hi : i ∈ ids) : mirror W w p i + w i ≤ W := by
      have := bx i hi; unfold mirror; omega
    have my (i) (hi : i ∈ ids) : mirror H h q i + h i ≤ H := by
      have := byy i hi; unfold mirror; omega
    have plain := fun f hf => sep f (List.mem_cons_of_mem e hf)
    have rot : ∀ f ∈ es, before w (mirror W w p) f ∨ before w (mirror W w p) f.swap ∨
        before h (mirror H h q) f ∨ before h (mirror H h q) f.swap := by
      intro f hf
      obtain ⟨a,b⟩ := domain f (List.mem_cons_of_mem _ hf)
      rcases plain f hf with t | t | t | t
      · exact .inr (.inl (reversed t (bx _ b)))
      · exact .inl (reversed t (bx _ a))
      · exact .inr (.inr (.inr (reversed t (byy _ b))))
      · exact .inr (.inr (.inl (reversed t (byy _ a))))
    obtain ⟨a,_⟩ := domain e List.mem_cons_self
    rw [reduced,Bool.and_eq_true] at done
    rcases sep e List.mem_cons_self with t | t | t | t
    · have := open_of_layout vx vy bx byy es [e] [] (one t) (empty _ _) plain
      simp [this] at done
    · have := open_of_layout vx vy mx my es [e] [] (one (reversed t (bx _ a))) (empty _ _) rot
      simp [this] at done
    · have := open_of_layout vx vy bx byy es [] [e] (empty _ _) (one t) plain
      simp [this] at done
    · have := open_of_layout vx vy mx my es [] [e] (empty _ _) (one (reversed t (byy _ a))) rot
      simp [this] at done

/-- For positive integer canvases, refute just the tallest cheaper height per width. -/
theorem area_bound {w h ids pairs A}
    (cuts : ∀ x, 0 < x → x < A → ¬ packing w h ids pairs (2*x) (2*((A-1)/x)))
    {W H : Nat} (pw : 0 < W) (ph : 0 < H) (ok : packing w h ids pairs (2*W) (2*H)) :
    A ≤ W*H := by
  apply Nat.le_of_not_lt
  intro lt
  have hw := Nat.le_mul_of_pos_right W ph
  have hh : H ≤ (A-1)/W := (Nat.le_div_iff_mul_le pw).mpr (by rw [Nat.mul_comm]; omega)
  obtain ⟨p,q,bx,byy,sep⟩ := ok
  exact cuts W pw (by omega) ⟨p,q,bx,fun i hi => by have := byy i hi; omega,sep⟩

end Center
