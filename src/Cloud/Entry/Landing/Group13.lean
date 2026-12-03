import Cloud.Entry.Landing.Decode
namespace FifthStrict.CloudEntry
def landGroup13 : Nat → List (Nat × Nat × Nat)
  | 15 => decodeLandingKeys "21,0,0"
  | 30 => decodeLandingKeys "30,0,0|30,1,0|30,2,0|30,3,0|30,4,0|30,5,0|30,6,0|30,7,0|147,0,0|147,1,0|233,0,0"
  | _ => []
end FifthStrict.CloudEntry
