import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0860
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b64 : Box := [(56593902016227524,75458536021636699),(339563412097365133,396157314113592655),(56593902016227522,113187804032455044),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0)]
theorem t64 : SemanticRoute.Enters reachableHybrid b64 :=
  checked 860 b64 ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩ (by decide +kernel)
end FifthStrict.CloudEntry.Mixed0860
