import Cloud.Entry.Mixed0359B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0359
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b4 : Box := [(0,18864634005409174),(198078657056796327,226375608064910089),(0,113187804032455044),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
theorem t4 : SemanticRoute.Enters reachableHybrid b4 :=
  join b4 b5 b6 2 (by decide +kernel) t5 t6
def b2 : Box := [(0,18864634005409174),(169781706048682566,226375608064910089),(0,113187804032455044),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
theorem t2 : SemanticRoute.Enters reachableHybrid b2 :=
  join b2 b3 b4 1 (by decide +kernel) t3 t4
def b1 : Box := [(0,37729268010818349),(169781706048682566,226375608064910089),(0,113187804032455044),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
theorem t1 : SemanticRoute.Enters reachableHybrid b1 :=
  join b1 b2 b7 0 (by decide +kernel) t2 t7
def b0 : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(0,113187804032455044),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
theorem t0 : SemanticRoute.Enters reachableHybrid b0 :=
  join b0 b1 b8 0 (by decide +kernel) t1 t8
theorem located : AngleRoots.atRoot 359 = some b0 := by decide +kernel
theorem enters : SemanticRoute.Enters reachableHybrid b0 := t0
end FifthStrict.CloudEntry.Mixed0359
