namespace FifthStrict.CloudEntry
def decodeLandingKeys (text : String) : List (Nat × Nat × Nat) :=
  (text.splitOn "|").filterMap fun row =>
    match row.splitOn "," with
    | [a,b,c] => do
        let x ← a.toNat?
        let y ← b.toNat?
        let z ← c.toNat?
        pure (x,y,z)
    | _ => none
end FifthStrict.CloudEntry
