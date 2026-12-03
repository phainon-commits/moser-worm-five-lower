import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure853
def root : Box := [(0,75458536021636699),(396157314113592655,452751216129820178),(0,113187804032455044),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,6,1,8,0],.fan [2,56597716537287424,5,5,2,3,1,8,0,15459877500640512,4,5,3,1,8,0],.fan [1,72057594037927936,5,5,3,1,4,8,0],.fan [3,16348669759004160,4,0,6,1,8,0,43542116453333248,5,5,3,1,4,8,0,12166807825590528,5,5,2,3,1,8,0],.fan [1,72057594037927936,5,5,2,3,4,8,0],.fan [2,61392626303286784,4,5,10,11,8,0,10664967734641152,5,5,9,10,11,8,0],.fan [3,625944325218048,5,5,2,10,11,8,0,22210551846047232,5,5,2,3,11,8,0,49221097866662656,4,5,10,11,8,0],.fan [1,72057594037927936,4,5,10,11,8,0],.fan [1,72057594037927936,5,5,9,10,11,8,0],.fan [3,60932067057236224,4,5,10,11,8,0,2637475660422912,4,5,2,3,8,0,8488051320268800,5,5,9,3,11,8,0],.fan [3,59990481859775232,4,5,10,11,8,0,3016440466167552,4,5,2,3,8,0,9050671711985152,5,5,9,3,11,8,0],.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,5,0,2,3,4,8,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,4,0,2,1,8,0],.fan [1,72057594037927936,4,0,2,1,4,0]],[9,10,11,11,12,0,5,4,13,3,14,15,16,17,2,4,8,18,19,5,3,7,20,21,3,5,22,2,23,6,1,24,0,23,0]⟩
theorem located : AngleRoots.atRoot 853 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 853 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure853
