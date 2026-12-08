import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0272
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b513 : Box := [(56593902016227524,75458536021636699),(113187804032455044,169781706048682566),(0,56593902016227522),(-43515148693940453,0),(-17221764975064777,0),(-43515148693940453,0),(-34443529950129554,0),(21757574346970226,43515148693940453),(-17221764975064777,0)]
def b514 : Box := [(56593902016227524,75458536021636699),(113187804032455044,169781706048682566),(56593902016227522,113187804032455044),(-43515148693940453,0),(-17221764975064777,0),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0)]
private def batchRows_Mixed0272B008 : List (Box × DirectRoute.IntegerPacket) := [(b513,⟨#[.fan [1,72057594037927936,5,0,2,10,11,4,0]],[9]⟩),(b514,⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩)]
private theorem batchOK_Mixed0272B008 : fastBatchCheck 272 batchRows_Mixed0272B008 = true := by native_decide
theorem t513 : SemanticRoute.Enters reachableHybrid b513 := checked_of_batch batchOK_Mixed0272B008 0 rfl
theorem t514 : SemanticRoute.Enters reachableHybrid b514 := checked_of_batch batchOK_Mixed0272B008 1 rfl
end FifthStrict.CloudEntry.Mixed0272
