import Cloud.Entry.Landing.Decode
namespace FifthStrict.CloudEntry
def landGroup14 : Nat → List (Nat × Nat × Nat)
  | 0 => decodeLandingKeys "70,0,0|70,1,0"
  | 3 => decodeLandingKeys "28,0,0|28,1,0|28,2,0|28,3,0|103,0,0|103,1,0|103,2,0|103,3,0|126,0,0|155,0,0|155,1,0"
  | 12 => decodeLandingKeys "42,0,0|75,0,0|75,1,0"
  | 14 => decodeLandingKeys "53,0,0|53,1,0|53,2,0|53,3,0|53,4,0|53,5,0|53,6,0"
  | 16 => decodeLandingKeys "5,0,0"
  | 17 => decodeLandingKeys "70,0,0|70,1,0|70,2,0|70,3,0|146,0,0"
  | 18 => decodeLandingKeys "50,0,0|50,1,0|50,2,0|50,3,0"
  | 19 => decodeLandingKeys "56,0,0|56,1,0|56,2,0|56,3,0"
  | 30 => decodeLandingKeys "151,0,0"
  | _ => []
end FifthStrict.CloudEntry
