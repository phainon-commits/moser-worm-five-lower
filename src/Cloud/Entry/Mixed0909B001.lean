import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0909
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b64 : Box := [(56593902016227524,75458536021636699),(424454265121706416,452751216129820178),(113187804032455044,226375608064910089),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(17221764975064777,34443529950129554),(-43515148693940453,0),(-34443529950129554,0)]
theorem t64 : SemanticRoute.Enters reachableHybrid b64 :=
  checked 909 b64 ⟨#[.fan [1,72057594037927936,4,0,12,1,8,0]],[9]⟩ (by decide +kernel)
end FifthStrict.CloudEntry.Mixed0909
