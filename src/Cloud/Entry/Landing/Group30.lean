import Cloud.Entry.Landing.Decode
namespace FifthStrict.CloudEntry
def landGroup30 : Nat → List (Nat × Nat × Nat)
  | 0 => decodeLandingKeys "51,0,0|51,1,0|51,2,0|51,3,0|193,0,0|207,2,0|214,0,0|214,1,0|214,2,0|214,3,0|214,4,0|214,5,0|214,6,0|214,7,0|322,0,0|322,1,0|562,0,0|637,0,0|637,1,0|654,0,0|654,1,0|710,0,0"
  | 2 => decodeLandingKeys "90,0,0|197,0,0"
  | 16 => decodeLandingKeys "9,0,0"
  | 18 => decodeLandingKeys "43,0,0|43,1,0|43,2,0|43,3,0|98,0,0|173,0,0"
  | 30 => decodeLandingKeys "85,0,0|85,1,0|98,0,0|98,1,0|136,0,0|136,1,0|136,2,0"
  | _ => []
end FifthStrict.CloudEntry
