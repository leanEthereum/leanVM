import Rv64mc.Heap.Llff
open Rv64mc.Heap.Llff
def pairs : List Nat → List Hole
  | a :: s :: t => ⟨a, s⟩ :: pairs t
  | _ => []
def fmt (hs : List Hole) : String := " ".intercalate (hs.map fun h => s!"{h.addr} {h.size}")
def main (args : List String) : IO Unit := do
  let lines ← IO.FS.lines args[0]!
  let mut out := #[]
  for l in lines do
    let t := l.splitOn " " |>.filter (· ≠ "")
    let ns := (t.drop 1).map String.toNat!
    match t.head! with
    | "d" =>
      let r := HoleList.deallocate ⟨pairs (ns.drop 2), 0x20000000, 0x78000000⟩ ns[0]! ns[1]!
      out := out.push (match r with | some l => fmt l.holes | none => "none")
    | _ =>
      let r := firstFit (pairs (ns.drop 2)) ns[0]! ns[1]!
      out := out.push (match r with | some (p, hs) => s!"{p} {fmt hs}" | none => "none")
  IO.FS.writeFile args[1]! ("\n".intercalate out.toList ++ "\n")
