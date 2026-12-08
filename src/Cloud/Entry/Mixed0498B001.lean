import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0498
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b64 : Box := [(56593902016227524,75458536021636699),(113187804032455044,169781706048682566),(169781706048682566,226375608064910089),(0,43515148693940453),(-17221764975064777,0),(0,43515148693940453),(-17221764975064777,0),(0,43515148693940453),(17221764975064777,34443529950129554)]
private def batchRows_Mixed0498B001 : List (Box × DirectRoute.IntegerPacket) := [(b64,⟨#[.fan [1,72057594037927936,4,0,2,9,10,0],.fan [4,28599172735139840,5,0,2,5,9,10,0,23039485849220352,4,0,2,9,10,0,12264767373012480,4,0,2,1,4,0,8154168080555264,4,0,8,1,6,0],.fan [1,72057594037927936,4,0,2,3,10,0]],[9,9,9,7,2,9,10,2,5,11,3]⟩)]
private theorem batchOK_Mixed0498B001 : fastBatchCheck 498 batchRows_Mixed0498B001 = true := by native_decide
theorem t64 : SemanticRoute.Enters reachableHybrid b64 := checked_of_batch batchOK_Mixed0498B001 0 rfl
end FifthStrict.CloudEntry.Mixed0498
