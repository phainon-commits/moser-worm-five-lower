import Dec03.SemanticRoute
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.MixedRoot0217
def rootBox : Box := [(0,75458536021636699),(0,113187804032455044),(169781706048682566,226375608064910089),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0)]
def packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,5,1,4,0,0],.fan [2,56294272815009024,4,8,5,1,4,0,15763321222918912,4,0,2,1,4,0],.fan [2,56955711892556800,4,8,5,1,4,0,15101882145371136,4,0,2,1,4,0],.fan [4,36747392332769280,4,8,5,1,4,0,9844460684981248,5,8,5,12,1,4,0,12419256737427968,4,8,5,12,9,0,13046484282749440,4,0,2,1,4,0],.chord 4 5 0 9,.fan [1,72057594037927936,4,8,5,3,4,0],.fan [1,72057594037927936,4,0,12,1,4,0],.fan [2,60202342547014400,4,0,5,1,4,0,11855251490913536,4,0,2,1,4,0],.fan [1,72057594037927936,5,0,5,1,4,8,0],.fan [1,72057594037927936,5,0,5,12,1,4,0],.fan [3,56838477262392832,5,0,5,12,9,8,0,3710335851085312,5,0,5,12,9,4,0,11508780924449792,4,0,12,1,10,0],.fan [1,72057594037927936,5,0,5,3,4,8,0],.fan [1,72057594037927936,3,0,1,4,0],.fan [1,72057594037927936,3,1,0,5,0],.fan [2,55422866785430272,5,8,5,3,4,0,0,16634727252497664,4,5,3,4,0,0],.fan [1,72057594037927936,5,8,5,1,4,7,0],.fan [1,72057594037927936,5,0,8,5,1,4,0],.fan [2,58405299046413312,5,5,3,4,7,0,0,13652294991514624,5,8,3,4,7,0,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,5,1,4,0],.fan [2,56632100801844224,5,8,5,2,1,4,0,15425493236083712,5,8,5,2,1,3,0],.fan [1,72057594037927936,4,8,5,1,4,0],.fan [1,72057594037927936,5,0,2,1,3,4,0],.fan [1,72057594037927936,4,0,2,3,4,0],.fan [1,72057594037927936,6,0,2,12,9,3,4,2,0,4,1,1,2,1,0,0]],[9,10,11,11,6,5,10,4,12,13,5,7,14,3,15,16,16,15,15,17,18,18,2,5,8,2,19,7,16,1,16,1,16,1,6,16,4,6,16,4,20,3,8,5,6,21,4,22,23,23,3,6,24,9,9,9,25,1,6,9,4,6,5,9,4,26,3,6,21,4,1,27,0,27,28,29,30,4,31,32,3,28,4,5,33,7,6,9,31,32,3,6,1,0,0]⟩
/-- Source root coordinates; checked only when this file is compiled. -/
theorem located : AngleRoots.atRoot 217 = some rootBox := by decide +kernel
/-- Conditional transfer: actual target, known boxes and their checks must be supplied. -/
theorem transfer (dest : Ledger) (known : List Box) (signed : Endpoint.AllClear known)
    (checked : DirectRoute.integerCheck dest known packet rootBox = true)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p rootBox) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest :=
  DirectRoute.integer_sound dest known signed packet rootBox checked p w inside
end FifthStrict.CloudRoute.MixedRoot0217
