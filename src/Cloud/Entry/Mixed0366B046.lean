import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0366
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b2944 : Box := [(37729268010818349,75458536021636699),(113187804032455044,169781706048682566),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
theorem t2944 : SemanticRoute.Enters reachableHybrid b2944 :=
  checked 366 b2944 ⟨#[.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,5,0,2,1,3,4,0],.fan [1,72057594037927936,4,0,9,1,10,0]],[9,10,10,3,10,4,10,4,11,2,0]⟩ (by decide +kernel)
end FifthStrict.CloudEntry.Mixed0366
