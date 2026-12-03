import Dec03.OriginalAnnotated
open MoserWorm.LowerBound.Certificate MoserWorm.LowerBound.Certificate.Chord
namespace FifthStrict.OriginalAnnotated

def readLabel (n : Nat) : Option Label :=
  if h : n < 13 then some ⟨n,h⟩ else none

def readNZ : List Nat → Option (NonzeroWitness × List Nat)
  | 0 :: rest => some (.coordinate,rest)
  | 1 :: k :: d :: rest => do
    if d>1 then none else return (.side (← readLabel k) (d=1),rest)
  | _ => none

def readWitness : Nat → List Nat → Option (Witness × List Nat)
  | 0, _ => none
  | _+1, 0::rest => some (.terminal,rest)
  | n+1, 1::r::rest => do
    let (w,tail) ← readWitness n rest
    return (.rotate r w,tail)
  | n+1, 2::i::j::d::rest => do
    if d>1 then none else
    let (nz,x) ← readNZ rest
    let (l,y) ← readWitness n x
    let (r,z) ← readWitness n y
    return (.cut i j (d=1) nz l r,z)
  | _+1, _ => none

def readFans : Nat → List Nat → Option AnnotatedLeaf
  | 0, [] => some []
  | 0, _ => none
  | n+1, weight::len::rest => do
    if len>rest.length then none else
    let labels ← (rest.take len).mapM readLabel
    let (w,tail) ← readWitness 65 (rest.drop len)
    return ⟨⟨(weight:Int),labels⟩,w⟩ :: (← readFans n tail)
  | _+1, _ => none

def parse (wire : String) : Option AnnotatedLeaf := do
  let words ← (wire.splitOn ",").mapM String.toNat?
  let n::rest := words | none
  readFans n rest

def decodeAt (rows dictionary : Array String) (part leaf : Nat) : Option AnnotatedLeaf := do
  if leaf=0 then none else
  let row ← rows[part]?
  let idText ← (row.splitOn ",")[leaf-1]?
  let key ← idText.toNat?
  if key=0 then none else
  let block ← dictionary[(key-1)/128]?
  let raw ← (block.splitOn "|")[(key-1)%128]?
  parse raw

example : readFans 1 [33,3,1,3,6,0] = some [⟨⟨33,[1,3,6]⟩,.terminal⟩] := by rfl
example : readFans 1 [1,3,1,3,15,0] = none := by rfl
end FifthStrict.OriginalAnnotated
