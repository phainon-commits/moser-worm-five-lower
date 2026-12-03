import Coverage.Historical.Reuse

namespace WormCoverage.Historical.Later

def readId (s : String) : Option SourceId := do
  let [a,b,c,d] := s.splitOn "," | none
  return (← a.toNat?, ← b.toNat?, ← c.toNat?, ← d.toNat?)

def readBox : List String → Option Box
  | [] => some []
  | a :: b :: rest => do
    let x ← a.toInt?
    let y ← b.toInt?
    if x > y then none
    else return (x,y) :: (← readBox rest)
  | _ => none

def readEdit (s : String) : Option Edit := do
  let [id,value] := s.splitOn ":" | none
  let a ← readId id
  if value == "_" then return (a,none)
  let coordinates ← readBox (value.splitOn ",")
  if coordinates.length == 9 then return (a,some coordinates) else none

def decodeEdits (s : String) : Option Edits := (s.splitOn "|").mapM readEdit

end WormCoverage.Historical.Later
