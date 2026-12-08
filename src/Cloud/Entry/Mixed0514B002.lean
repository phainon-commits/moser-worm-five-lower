import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0514
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b128 : Box := [(56593902016227524,75458536021636699),(226375608064910089,282969510081137611),(56593902016227522,113187804032455044),(-43515148693940453,0),(-17221764975064777,0),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
private def batchRows_Mixed0514B002 : List (Box × DirectRoute.IntegerPacket) := [(b128,⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩)]
private theorem batchOK_Mixed0514B002 : fastBatchCheck 514 batchRows_Mixed0514B002 = true := by native_decide
theorem t128 : SemanticRoute.Enters reachableHybrid b128 := checked_of_batch batchOK_Mixed0514B002 0 rfl
end FifthStrict.CloudEntry.Mixed0514
