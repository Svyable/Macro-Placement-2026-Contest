import Lean.Data.Json
import Center

open Lean

structure Input where
  width : Nat
  height : Nat
  boxes : List (List Nat)
  deriving FromJson

def main : IO UInt32 := do
  let data ← (← IO.getStdin).getLine
  let .ok (q : Input) := Json.parse data >>= fromJson? | return 2
  let mut boxes := []
  for row in q.boxes do
    let [cx, cy, w, h] := row | return 2
    boxes := Center.Box.mk cx cy w h :: boxes
  let ok := Center.check q.width q.height boxes.reverse
  IO.println (if ok then "PASS" else "FAIL")
  return if ok then 0 else 1
