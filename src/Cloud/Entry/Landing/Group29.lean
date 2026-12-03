import Cloud.Entry.Landing.Decode
namespace FifthStrict.CloudEntry
def landGroup29 : Nat → List (Nat × Nat × Nat)
  | 0 => decodeLandingKeys "28,0,0|28,1,0|93,0,0|93,1,0"
  | 16 => decodeLandingKeys "126,0,0|126,1,0|135,1,0|141,0,0|257,0,0|286,0,0|378,0,0|378,1,0|378,2,0"
  | 30 => decodeLandingKeys "24,0,0|24,1,0|24,2,0|24,3,0"
  | _ => []
end FifthStrict.CloudEntry
