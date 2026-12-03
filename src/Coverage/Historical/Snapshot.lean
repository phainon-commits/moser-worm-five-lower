import Coverage.Historical.EditCodec

namespace WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later

structure Snapshot where
  atomBlocks : List String
  shardRows : Array String

def readAtom (text : String) : Option Interval := do
  let [a,b] := text.splitOn "," | none
  let l ← a.toInt?
  let r ← b.toInt?
  if l ≤ r then return (l,r) else none

def atoms (view : Snapshot) : Array (Option Interval) :=
  (view.atomBlocks.flatMap (fun s => (s.splitOn "|").map readAtom)).toArray

def rowIn (bank : Array (Option Interval)) (part : Nat) (text : String) :
    Option (SourceId × Box) := do
  let l :: s :: t :: entries := text.splitOn "," | none
  let k : SourceId := (part,← l.toNat?,← s.toNat?,← t.toNat?)
  if entries.length != 9 then none
  else
    let box ← entries.mapM fun v => do
      let j ← v.toNat?
      let a ← bank[j]?
      a
    return (k,box)

def Snapshot.lookup (s : Snapshot) : Ledger := fun id =>
  let b := atoms s
  let tape := (s.shardRows[id.1]?).getD ""
  (tape.splitOn "|").findSome? fun r => do
    let (k,bb) ← rowIn b id.1 r
    if k = id then return bb else none

def Snapshot.has (s : Snapshot) (x : Nat → ℝ) : Prop := member x s.lookup

end WormCoverage.Historical.Upstream
