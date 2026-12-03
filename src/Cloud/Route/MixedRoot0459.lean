import Dec03.SemanticRoute
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.MixedRoot0459
def rootBox : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
def packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,3,1,0,8,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,4,7,8,1,10,0],.cheap,.fan [2,46899257010908160,5,11,2,1,3,10,0,25158337027019776,4,11,2,1,3,0],.corner [1,72057594037927936,5,11,2,1,3,10,0] [10,0,0],.fan [2,26618558985981952,4,11,2,3,4,0,45439035051945984,5,11,2,1,3,10,0],.fan [1,72057594037927936,5,0,2,1,3,4,0],.fan [1,72057594037927936,4,0,2,3,4,0]],[9,10,11,12,12,12,13,12,14,14,14,5,5,15,3,1,2,1,6,6,13,16,17,7,16,8,18,3,19,20,3,7,9,4,2,6,1,0,0]⟩
/-- Source root coordinates; checked only when this file is compiled. -/
theorem located : AngleRoots.atRoot 459 = some rootBox := by decide +kernel
/-- Conditional transfer: actual target, known boxes and their checks must be supplied. -/
theorem transfer (dest : Ledger) (known : List Box) (signed : Endpoint.AllClear known)
    (checked : DirectRoute.integerCheck dest known packet rootBox = true)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p rootBox) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest :=
  DirectRoute.integer_sound dest known signed packet rootBox checked p w inside
end FifthStrict.CloudRoute.MixedRoot0459
