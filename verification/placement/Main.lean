import Lean.Data.Json
import Center

open Lean
structure Refutation where
  width : Nat
  height : Nat
  sizes : Array (Nat × Nat)
  dx : Center.Database
  dy : Center.Database
  symmetric? : Option Bool
  deriving FromJson

def rejected (q : Refutation) : Bool := Id.run do
  let n := q.sizes.size
  let ids := List.range n
  if !(q.dx ++ q.dy).flatten.all (fun e => e.1 < n && e.2 < n) then return false
  if !q.dx.all (Center.blocked (fun i => 2*q.sizes[i]!.1) ids (2*q.width)) then return false
  if !q.dy.all (Center.blocked (fun i => 2*q.sizes[i]!.2) ids (2*q.height)) then return false
  let pairs := ids.flatMap fun i => (ids.drop (i+1)).map fun j => (i,j)
  if q.symmetric?.getD false then return Center.reduced q.dx q.dy pairs
  return Center.closed q.dx q.dy pairs [] []

def refute (data : String) : IO UInt32 := do
  let .ok (q : Refutation) := Json.parse data >>= fromJson? | return 2
  if !rejected q then return 1
  IO.println "UNSAT"
  return 0

structure AreaInput where
  width : Nat
  height : Nat
  boxes : List (List Nat)
  cuts : List Refutation
  deriving FromJson

def checkArea (data : String) : IO UInt32 := do
  let .ok (q : AreaInput) := Json.parse data >>= fromJson? | return 2
  let mut boxes := []
  for row in q.boxes do
    let [x,y,w,h] := row | return 2
    boxes := Center.Box.mk x y w h :: boxes
  let sizes := (boxes.reverse.map Center.size).toArray
  if !Center.check q.width q.height boxes.reverse then return 1
  let area := q.width * q.height
  if area == 0 || q.cuts.length != area-1 then return 1
  for (cut,i) in q.cuts.zipIdx do
    if cut.width != i+1 || cut.height != (area-1)/(i+1) then return 1
    if cut.sizes != sizes || !rejected cut then return 1
  IO.println area
  return 0

structure ConflictInput where
  widths : Array Nat
  limit : Nat
  core : List Center.Arc
  repairs : List (Array Nat)
  branches : List (List Center.Arc)
  deriving FromJson

def prune (data : String) : IO UInt32 := do
  let .ok (q : ConflictInput) := Json.parse data >>= fromJson? | return 2
  let n := q.widths.size
  if q.core.length != q.repairs.length || q.core.eraseDups.length != q.core.length then return 2
  if !(q.core ++ q.branches.flatten).all (fun e => e.1 < n && e.2 < n) then return 2
  if !q.repairs.all (fun a => a.size == n) then return 2
  let repair := fun e i => ((q.core.zip q.repairs).lookup e).getD #[] |>.getD i 0
  if !Center.conflict (fun i => q.widths[i]!) (List.range n) q.limit q.core repair then return 1
  let kept := q.branches.filter (fun s => !(q.core.all fun e => s.contains e))
  IO.println (toJson kept).compress
  return 0

structure Plan where
  width : Nat
  height : Nat
  sizes : Array (Nat × Nat)
  horizontal : List Center.Arc
  vertical : List Center.Arc
  deriving FromJson

def reconstruct (data : String) : IO UInt32 := do
  let .ok (q : Plan) := Json.parse data >>= fromJson? | return 2
  let n := q.sizes.size
  let xs := q.horizontal
  let ys := q.vertical
  if !(Center.ordered xs && Center.ordered ys) then return 2
  if !(xs ++ ys).all (fun e => e.1 < n && e.2 < n) then return 2
  let w := fun i => (q.sizes[i]!).1
  let h := fun i => (q.sizes[i]!).2
  let tx := Center.table w xs
  let ty := Center.table h ys
  let bs := (List.range n).map fun i =>
    Center.Box.mk (2 * Center.lookup tx i + w i) (2 * Center.lookup ty i + h i) (w i) (h i)
  if !Center.check q.width q.height bs then return 1
  IO.println (toJson (bs.map fun b => [b.cx,b.cy,b.w,b.h])).compress
  return 0


structure Input where
  width : Nat
  height : Nat
  boxes : List (List Nat)
  deriving FromJson

def main (args : List String) : IO UInt32 := do
  let data ← (← IO.getStdin).getLine
  if args == ["area"] then return ← checkArea data
  if args == ["refute"] then return ← refute data
  if args == ["prune"] then return ← prune data
  if args == ["compact"] then return ← reconstruct data
  let .ok (q : Input) := Json.parse data >>= fromJson? | return 2
  if args == ["solve"] then
    let mut sizes := []
    for row in q.boxes do
      let [w, h] := row | return 2
      sizes := (w,h) :: sizes
    match Center.solve q.width q.height sizes.reverse with
    | none => IO.println "UNSAT"; return 1
    | some bs =>
      IO.println (toJson (bs.map fun b => [b.cx,b.cy,b.w,b.h])).compress
      return 0
  if !args.isEmpty then return 2
  let mut boxes := []
  for row in q.boxes do
    let [cx, cy, w, h] := row | return 2
    boxes := Center.Box.mk cx cy w h :: boxes
  let ok := Center.check q.width q.height boxes.reverse
  IO.println (if ok then "PASS" else "FAIL")
  return if ok then 0 else 1
