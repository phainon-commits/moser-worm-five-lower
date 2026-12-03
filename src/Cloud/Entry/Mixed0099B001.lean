import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0099
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b65 : Box := [(56593902016227524,75458536021636699),(56593902016227522,113187804032455044),(0,56593902016227522),(0,43515148693940453),(-17221764975064777,0),(0,43515148693940453),(-17221764975064777,0),(-21757574346970227,0),(17221764975064777,34443529950129554)]
theorem t65 : SemanticRoute.Enters reachableHybrid b65 :=
  checked 99 b65 ⟨#[.fan [1,72057594037927936,4,0,2,1,11,0]],[9]⟩ (by decide +kernel)
def b66 : Box := [(56593902016227524,75458536021636699),(56593902016227522,113187804032455044),(56593902016227522,113187804032455044),(0,43515148693940453),(-17221764975064777,0),(0,43515148693940453),(-17221764975064777,0),(-21757574346970227,0),(0,34443529950129554)]
theorem t66 : SemanticRoute.Enters reachableHybrid b66 :=
  checked 99 b66 ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩ (by decide +kernel)
end FifthStrict.CloudEntry.Mixed0099
