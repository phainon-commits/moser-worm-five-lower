import Cloud.Entry.Landing.Decode
namespace FifthStrict.CloudEntry
def landGroup05 : Nat → List (Nat × Nat × Nat)
  | 23 => decodeLandingKeys "43,0,0"
  | 31 => decodeLandingKeys "9,0,0|9,1,0|9,2,0|9,3,0|9,4,0|9,5,0|9,6,0|9,7,0"
  | _ => []
end FifthStrict.CloudEntry
