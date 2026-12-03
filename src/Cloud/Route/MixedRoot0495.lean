import Dec03.SemanticRoute
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.MixedRoot0495
def rootBox : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
def packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,4,0,12,1,10,0],.fan [1,72057594037927936,5,0,8,1,5,6,0],.corner [2,17989985764724992,4,0,8,1,4,0,54067608273202944,5,0,8,1,5,6,0] [2,8,0,0,0],.chord 2 4 1 11,.fan [1,72057594037927936,4,0,8,5,4,0],.fan [1,72057594037927936,4,0,8,5,10,0],.fan [1,72057594037927936,5,0,12,3,4,10,0],.fan [2,57264825504487680,5,11,2,3,4,10,0,14792768533440256,5,0,12,3,4,10,0],.fan [3,17923239973618176,5,0,8,3,5,4,0,16335235239800576,4,0,3,5,4,0,37799118824509184,5,0,2,3,5,4,0],.fan [1,72057594037927936,5,0,2,3,4,10,0],.fan [1,72057594037927936,3,0,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.corner [2,69644045813309440,4,11,2,1,3,0,2413548224618496,5,11,0,12,1,10,0] [10,0,0],.fan [2,67522324388140288,4,11,2,1,3,0,4535269649787648,5,11,0,12,1,10,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [3,67342083104252416,5,11,2,1,3,10,0,39251225040384,5,11,0,12,1,10,0,4676259708635136,4,12,1,3,10,0],.fan [1,72057594037927936,5,0,2,1,3,4,0],.fan [2,63538089350306304,5,11,2,1,3,10,0,8519504687621632,4,0,12,3,10,0],.fan [3,38753562570598656,4,11,2,3,4,0,27714434634527488,5,11,2,1,3,10,0,5589596832801792,5,11,0,12,3,10,0],.fan [1,72057594037927936,4,0,2,3,4,0],.fan [1,72057594037927936,3,0,1,10,0],.fan [2,66359765294775808,5,11,2,1,3,10,0,5697828743152128,5,11,0,1,3,10,0],.fan [1,72057594037927936,5,0,2,1,3,10,0]],[9,10,11,12,1,11,6,11,11,13,14,14,4,15,8,7,14,5,14,5,11,6,1,11,6,1,5,11,6,16,17,17,17,17,17,2,7,17,3,7,17,3,7,2,18,5,19,8,3,2,20,4,1,21,0,21,9,22,23,0,24,25,2,7,23,8,24,26,27,28,2,3,26,29,3,7,2,30,31,31,32,2,31,8,31,3,7,2,8,7,1,0,0]⟩
/-- Source root coordinates; checked only when this file is compiled. -/
theorem located : AngleRoots.atRoot 495 = some rootBox := by decide +kernel
/-- Conditional transfer: actual target, known boxes and their checks must be supplied. -/
theorem transfer (dest : Ledger) (known : List Box) (signed : Endpoint.AllClear known)
    (checked : DirectRoute.integerCheck dest known packet rootBox = true)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p rootBox) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest :=
  DirectRoute.integer_sound dest known signed packet rootBox checked p w inside
end FifthStrict.CloudRoute.MixedRoot0495
