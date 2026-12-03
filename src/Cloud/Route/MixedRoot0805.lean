import Dec03.SemanticRoute
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.MixedRoot0805
def rootBox : Box := [(0,75458536021636699),(396157314113592655,452751216129820178),(0,113187804032455044),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0)]
def packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,6,1,8,0],.fan [1,72057594037927936,4,3,1,8,0,0],.fan [3,45969842869462528,5,2,6,1,8,0,0,24709174079601152,5,2,3,1,4,0,0,1378577088864256,5,2,3,1,8,0,0],.fan [1,72057594037927936,5,9,6,1,7,8,0],.fan [1,72057594037927936,6,7,8,12,9,6,1,2,0,3,1,1,8,1,0,0],.fan [1,72057594037927936,5,12,9,6,1,8,0],.fan [1,72057594037927936,5,9,10,1,8,0,0],.fan [4,24834981645362944,4,2,1,4,0,0,14891295680065792,5,2,6,1,8,0,0,31990739351678720,5,2,3,1,4,0,0,340577360820480,5,2,1,7,8,0,0],.fan [1,72057594037927936,5,2,6,1,7,4,0],.fan [1,72057594037927936,5,2,3,1,4,0,0],.fan [1,72057594037927936,6,0,2,6,1,7,8,0],.fan [1,72057594037927936,6,0,2,6,1,7,8,2,0,3,1,1,2,1,0,0],.corner [1,72057594037927936,6,7,8,0,2,6,1,0] [2,0,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,5,6,1,7,8,0,0],.fan [1,72057594037927936,5,3,1,7,8,0,0],.corner [1,72057594037927936,5,1,7,8,4,2,0] [0],.corner [1,72057594037927936,8,9,10,1,7,8,4,0,12,2,2,6,1,1,7,1,0,0] [0],.corner [1,72057594037927936,6,9,3,1,7,8,12,1,4,0] [9,0,0],.corner [1,72057594037927936,7,9,10,1,7,8,4,0,2,2,5,1,1,7,1,0,0] [0],.corner [2,26679904419286016,5,3,1,7,8,0,0,45377689618641920,4,0,2,1,4,0] [0],.corner [1,72057594037927936,5,2,1,7,8,0,0] [0],.corner [1,72057594037927936,5,12,9,1,8,0,0] [0],.cheap,.fan [1,72057594037927936,6,6,7,8,4,0,2,2,0,2,1,1,7,1,0,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,2,1,8,0,0]],[9,10,11,12,12,13,14,2,8,15,16,16,17,18,19,0,3,4,4,8,7,7,1,20,21,1,5,22,2,23,24,24,24,25,26,27,8,28,29,30,31,2,29,5,4,29,6,8,7,3,0,4,4,1,23,6,32,5,22,2,6,33,5,10,6,4,1,34,0,35,0]⟩
/-- Source root coordinates; checked only when this file is compiled. -/
theorem located : AngleRoots.atRoot 805 = some rootBox := by decide +kernel
/-- Conditional transfer: actual target, known boxes and their checks must be supplied. -/
theorem transfer (dest : Ledger) (known : List Box) (signed : Endpoint.AllClear known)
    (checked : DirectRoute.integerCheck dest known packet rootBox = true)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p rootBox) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest :=
  DirectRoute.integer_sound dest known signed packet rootBox checked p w inside
end FifthStrict.CloudRoute.MixedRoot0805
