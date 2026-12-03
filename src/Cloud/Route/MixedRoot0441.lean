import Dec03.SemanticRoute
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.MixedRoot0441
def rootBox : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0)]
def packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [3,34246877873207040,4,4,0,2,1,0,31525167399045376,5,4,0,2,1,3,0,6285548765675520,5,4,0,2,8,1,0],.cheap,.fan [1,72057594037927936,4,4,2,8,1,0],.fan [2,27404212466025728,5,0,2,8,1,4,0,44653381571902208,5,0,2,1,3,4,0],.fan [2,69629260164275968,5,4,0,2,1,3,0,2428333873651968,4,4,2,8,1,0],.fan [1,72057594037927936,5,4,2,8,1,3,0],.fan [3,24024310834356992,4,4,0,8,1,0,42395928500177664,5,4,0,8,1,3,0,5637354703393280,5,4,0,2,8,1,0],.fan [3,37836386574737920,4,4,0,2,1,0,29386417053664512,5,4,0,2,1,3,0,4834790409525504,4,4,2,1,3,0],.fan [3,26665462371900928,4,4,0,12,1,0,35973682555898112,5,4,0,12,1,3,0,9418449110128896,4,4,7,12,5,0]],[9,10,11,12,13,14,15,16,3,6,6,2,12,17,18,6,17,3,2,0,19,4,20,4,21,4,1,0,0]⟩
/-- Source root coordinates; checked only when this file is compiled. -/
theorem located : AngleRoots.atRoot 441 = some rootBox := by decide +kernel
/-- Conditional transfer: actual target, known boxes and their checks must be supplied. -/
theorem transfer (dest : Ledger) (known : List Box) (signed : Endpoint.AllClear known)
    (checked : DirectRoute.integerCheck dest known packet rootBox = true)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p rootBox) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest :=
  DirectRoute.integer_sound dest known signed packet rootBox checked p w inside
end FifthStrict.CloudRoute.MixedRoot0441
