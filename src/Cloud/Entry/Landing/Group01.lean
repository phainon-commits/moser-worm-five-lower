import Cloud.Entry.Landing.Decode
namespace FifthStrict.CloudEntry
def landGroup01 : Nat → List (Nat × Nat × Nat)
  | 12 => decodeLandingKeys "336,0,0|336,1,0|478,0,0|520,0,0|520,1,0"
  | 16 => decodeLandingKeys "207,0,0|207,1,0"
  | _ => []
end FifthStrict.CloudEntry
