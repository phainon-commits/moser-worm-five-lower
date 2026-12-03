import Cloud.Entry.Landing.Decode
namespace FifthStrict.CloudEntry
def landGroup17 : Nat → List (Nat × Nat × Nat)
  | 17 => decodeLandingKeys "80,0,0|80,1,0|337,0,0"
  | 19 => decodeLandingKeys "266,0,0|266,2,0"
  | _ => []
end FifthStrict.CloudEntry
