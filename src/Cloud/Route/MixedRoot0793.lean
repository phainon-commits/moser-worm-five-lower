import Dec03.SemanticRoute
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.MixedRoot0793
def rootBox : Box := [(0,75458536021636699),(396157314113592655,452751216129820178),(0,113187804032455044),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0)]
def packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,6,1,8,0],.fan [1,72057594037927936,5,5,6,1,4,0,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,6,1,4,0,0],.fan [1,72057594037927936,5,4,9,10,11,1,0],.fan [1,72057594037927936,5,4,5,6,1,8,0],.fan [3,28529771180958976,4,4,2,1,3,0,36400782109465088,5,4,2,10,1,11,0,7127040747503872,5,4,2,10,11,3,0],.fan [1,72057594037927936,5,4,0,6,1,3,0],.fan [3,50400183470065152,5,4,0,2,10,11,0,17395125023249920,5,4,2,10,11,3,0,4262285544612864,4,4,9,10,11,0],.fan [1,72057594037927936,5,0,5,6,1,4,0],.fan [2,43513857940311808,6,8,0,5,2,6,1,2,1,5,1,1,5,1,0,0,28543736097616128,5,0,2,1,3,4,0],.fan [1,72057594037927936,5,5,1,3,4,0,0],.fan [1,72057594037927936,4,5,1,3,4,0],.cheap,.fan [1,72057594037927936,4,9,10,1,4,0],.fan [3,28912101735663360,5,5,6,10,11,4,0,41633987236239360,5,5,1,3,4,0,0,1511505066025216,4,9,1,11,4,0],.fan [1,72057594037927936,4,4,9,10,1,0],.fan [2,59851245776971520,6,6,11,3,4,0,5,0,12206348260956416,5,4,9,6,10,11,0],.fan [1,72057594037927936,4,4,9,1,11,0],.fan [2,55895825275991552,6,6,11,3,4,0,5,0,16161768761936384,5,9,6,10,11,4,0],.fan [1,72057594037927936,4,9,1,11,4,0],.fan [2,6526184354488576,5,9,10,1,4,0,0,65531409683439360,5,0,2,10,11,4,0],.fan [1,72057594037927936,4,0,9,1,10,0]],[9,10,1,11,0,11,9,12,13,14,15,14,14,16,4,1,3,17,7,1,8,18,19,6,20,20,9,20,21,22,5,23,24,8,3,20,3,20,3,6,20,25,26,27,2,8,23,28,29,2,8,3,20,3,20,3,6,5,20,0,1,20,1,6,20,4,6,4,3,6,12,4,30,7,31,2,1,0,0]⟩
/-- Source root coordinates; checked only when this file is compiled. -/
theorem located : AngleRoots.atRoot 793 = some rootBox := by decide +kernel
/-- Conditional transfer: actual target, known boxes and their checks must be supplied. -/
theorem transfer (dest : Ledger) (known : List Box) (signed : Endpoint.AllClear known)
    (checked : DirectRoute.integerCheck dest known packet rootBox = true)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p rootBox) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest :=
  DirectRoute.integer_sound dest known signed packet rootBox checked p w inside
end FifthStrict.CloudRoute.MixedRoot0793
