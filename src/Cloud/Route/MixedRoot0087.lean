import Dec03.SemanticRoute
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.MixedRoot0087
def rootBox : Box := [(0,75458536021636699),(56593902016227522,113187804032455044),(0,113187804032455044),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554)]
def packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,2,1,7,0],.fan [2,56229234161155584,6,2,3,1,4,7,8,0,15828359876772352,4,8,5,1,7,0],.fan [1,72057594037927936,5,8,2,3,4,7,0],.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,5,0,2,3,4,7,0],.fan [1,72057594037927936,5,0,2,3,11,4,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,3,1,0,2,0],.corner [1,72057594037927936,4,8,2,1,7,0] [0],.land 87 17 0 0,.corner [1,72057594037927936,6,0,8,2,1,11,12,2,0,3,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,0,8,2,1,10,11,7,2,2,6,1,1,1,1,0,0] [10,12,0,0,0],.fan [1,72057594037927936,4,8,2,1,7,0],.fan [3,8765290266493440,5,0,8,2,1,7,0,43764864539607296,5,0,2,1,6,7,0,19527439231827200,4,0,2,1,4,0],.fan [1,72057594037927936,5,0,2,1,3,7,0],.fan [2,71018469835104768,4,0,2,3,7,0,1039124202823168,4,8,2,3,7,0]],[9,10,11,3,12,13,13,3,3,14,7,5,4,9,6,15,2,16,0,16,17,9,9,9,9,18,19,20,8,21,7,5,22,23,5,22,24,5,0,1,1,1,9,6,4,15,2,9,6,4,9,6,25,25,25,6,4,15,2,25,3,25,6,25,6,3,4,0,0]⟩
/-- Source root coordinates; checked only when this file is compiled. -/
theorem located : AngleRoots.atRoot 87 = some rootBox := by decide +kernel
/-- Conditional transfer: actual target, known boxes and their checks must be supplied. -/
theorem transfer (dest : Ledger) (known : List Box) (signed : Endpoint.AllClear known)
    (checked : DirectRoute.integerCheck dest known packet rootBox = true)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p rootBox) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest :=
  DirectRoute.integer_sound dest known signed packet rootBox checked p w inside
end FifthStrict.CloudRoute.MixedRoot0087
