import Dec03.SemanticRoute
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.MixedRoot0359
def rootBox : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(0,113187804032455044),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
def packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,6,0],.fan [2,25317858718657536,5,2,3,1,11,12,0,46739735319270400,5,9,2,3,1,12,0],.fan [1,72057594037927936,5,2,3,1,6,12,0],.fan [1,72057594037927936,5,12,2,3,1,11,0],.fan [1,72057594037927936,4,9,2,1,11,0],.fan [3,35761003168130560,6,1,6,12,9,2,3,0,21580132418351104,5,9,3,1,6,12,0,14716458451446272,4,2,1,11,12,0],.fan [1,72057594037927936,6,1,6,12,9,2,3,0],.fan [1,72057594037927936,4,9,2,3,11,0],.chord 2 6 3 12,.fan [1,72057594037927936,4,9,8,1,6,0],.fan [1,72057594037927936,5,9,2,1,11,12,0],.fan [2,70519177248715776,5,9,8,1,5,12,0,1538416789212160,5,9,2,1,5,6,0],.fan [4,32848676837806592,4,9,8,1,6,0,2359775632652800,5,12,9,8,1,11,0,30512576785997568,5,12,9,8,1,5,0,6336564781470976,4,0,9,1,11,0],.fan [2,55887824496161280,5,2,1,5,6,12,0,16169769541766656,5,9,1,5,6,12,0],.fan [1,72057594037927936,4,2,3,4,12,0],.fan [3,42371360477043456,5,9,8,5,6,12,0,27016199929772032,4,9,8,5,12,0,2670033631112448,5,9,2,3,11,12,0],.fan [1,72057594037927936,4,0,2,1,6,0],.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,4,0,2,3,4,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,5,2,1,5,6,0,0]],[9,10,11,12,2,13,8,14,13,8,5,11,13,8,15,13,8,11,16,8,17,5,3,5,3,18,19,8,20,21,2,7,4,22,6,23,3,24,5,4,25,26,27,3,25,6,4,7,28,2,1,29,0,29,9,30,1,0,0]⟩
/-- Source root coordinates; checked only when this file is compiled. -/
theorem located : AngleRoots.atRoot 359 = some rootBox := by decide +kernel
/-- Conditional transfer: actual target, known boxes and their checks must be supplied. -/
theorem transfer (dest : Ledger) (known : List Box) (signed : Endpoint.AllClear known)
    (checked : DirectRoute.integerCheck dest known packet rootBox = true)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p rootBox) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest :=
  DirectRoute.integer_sound dest known signed packet rootBox checked p w inside
end FifthStrict.CloudRoute.MixedRoot0359
