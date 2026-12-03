import Cloud.Entry.Mixed0036B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0036
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b5 : Box := [(0,18864634005409174),(0,56593902016227522),(0,113187804032455044),(-43515148693940453,0),(-17221764975064777,0),(0,43515148693940453),(0,17221764975064777),(-43515148693940453,0),(-34443529950129554,0)]
theorem t5 : SemanticRoute.Enters reachableHybrid b5 :=
  join b5 b6 b7 6 (by decide +kernel) t6 t7
def b3 : Box := [(0,18864634005409174),(0,56593902016227522),(0,113187804032455044),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(0,17221764975064777),(-43515148693940453,0),(-34443529950129554,0)]
theorem t3 : SemanticRoute.Enters reachableHybrid b3 :=
  join b3 b4 b5 4 (by decide +kernel) t4 t5
def b2 : Box := [(0,18864634005409174),(0,56593902016227522),(0,113187804032455044),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0)]
theorem t2 : SemanticRoute.Enters reachableHybrid b2 :=
  join b2 b3 b8 6 (by decide +kernel) t3 t8
def b1 : Box := [(0,37729268010818349),(0,56593902016227522),(0,113187804032455044),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0)]
theorem t1 : SemanticRoute.Enters reachableHybrid b1 :=
  join b1 b2 b9 0 (by decide +kernel) t2 t9
def b0 : Box := [(0,75458536021636699),(0,56593902016227522),(0,113187804032455044),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0)]
theorem t0 : SemanticRoute.Enters reachableHybrid b0 :=
  join b0 b1 b10 0 (by decide +kernel) t1 t10
theorem located : AngleRoots.atRoot 36 = some b0 := by decide +kernel
theorem enters : SemanticRoute.Enters reachableHybrid b0 := t0
end FifthStrict.CloudEntry.Mixed0036
