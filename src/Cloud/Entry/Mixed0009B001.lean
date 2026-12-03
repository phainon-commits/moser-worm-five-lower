import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0009
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b64 : Box := [(56593902016227524,75458536021636699),(56593902016227522,113187804032455044),(0,113187804032455044),(-43515148693940453,0),(17221764975064777,34443529950129554),(-21757574346970227,0),(-17221764975064777,0),(-21757574346970227,0),(-34443529950129554,0)]
theorem t64 : SemanticRoute.Enters reachableHybrid b64 :=
  checked 9 b64 ⟨#[.fan [1,72057594037927936,4,5,1,4,0,0]],[9]⟩ (by decide +kernel)
end FifthStrict.CloudEntry.Mixed0009
