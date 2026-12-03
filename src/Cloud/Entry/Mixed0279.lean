import Cloud.Entry.Mixed0279B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0279
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b0 : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(0,113187804032455044),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554)]
theorem t0 : SemanticRoute.Enters reachableHybrid b0 :=
  join b0 b1 b2 0 (by decide +kernel) t1 t2
theorem located : AngleRoots.atRoot 279 = some b0 := by decide +kernel
theorem enters : SemanticRoute.Enters reachableHybrid b0 := t0
end FifthStrict.CloudEntry.Mixed0279
