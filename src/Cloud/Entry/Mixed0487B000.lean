import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0487
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b0 : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
theorem t0 : SemanticRoute.Enters reachableHybrid b0 :=
  checked 487 b0 ⟨#[.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,4,0,12,1,10,0],.cheap,.fan [1,72057594037927936,5,0,2,3,5,6,0],.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,4,0,2,3,4,0],.fan [1,72057594037927936,5,0,2,1,5,6,0],.fan [1,72057594037927936,4,0,2,1,4,0]],[9,10,11,12,5,13,14,3,4,15,6,2,1,16,0,16,9,15,1,0,0]⟩ (by decide +kernel)
end FifthStrict.CloudEntry.Mixed0487
