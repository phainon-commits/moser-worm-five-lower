import Cloud.Entry.Mixed0554B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0554
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b5 : Box := [(56593902016227524,75458536021636699),(226375608064910089,282969510081137611),(0,56593902016227522),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
theorem t5 : SemanticRoute.Enters reachableHybrid b5 :=
  join b5 b6 b7 6 (by decide +kernel) t6 t7
def b4 : Box := [(56593902016227524,75458536021636699),(226375608064910089,282969510081137611),(0,113187804032455044),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
theorem t4 : SemanticRoute.Enters reachableHybrid b4 :=
  join b4 b5 b8 2 (by decide +kernel) t5 t8
def b2 : Box := [(37729268010818349,75458536021636699),(226375608064910089,282969510081137611),(0,113187804032455044),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
theorem t2 : SemanticRoute.Enters reachableHybrid b2 :=
  join b2 b3 b4 0 (by decide +kernel) t3 t4
def b0 : Box := [(0,75458536021636699),(226375608064910089,282969510081137611),(0,113187804032455044),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
theorem t0 : SemanticRoute.Enters reachableHybrid b0 :=
  join b0 b1 b2 0 (by decide +kernel) t1 t2
theorem located : AngleRoots.atRoot 554 = some b0 := by decide +kernel
theorem enters : SemanticRoute.Enters reachableHybrid b0 := t0
end FifthStrict.CloudEntry.Mixed0554
