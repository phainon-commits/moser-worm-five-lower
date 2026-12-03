import Cloud.Entry.Landing.Decode
namespace FifthStrict.CloudEntry
def landGroup21 : Nat → List (Nat × Nat × Nat)
  | 3 => decodeLandingKeys "189,0,0|189,1,0|189,2,0|189,3,0"
  | 19 => decodeLandingKeys "442,0,0"
  | _ => []
end FifthStrict.CloudEntry
