import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0390
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b128 : Box := [(56593902016227524,75458536021636699),(113187804032455044,169781706048682566),(169781706048682566,226375608064910089),(-43515148693940453,0),(-17221764975064777,0),(-43515148693940453,0),(0,34443529950129554),(-21757574346970227,0),(17221764975064777,34443529950129554)]
private def batchRows_Mixed0390B002 : List (Box × DirectRoute.IntegerPacket) := [(b128,⟨#[.fan [1,72057594037927936,4,0,2,1,10,0]],[9]⟩)]
private theorem batchOK_Mixed0390B002 : fastBatchCheck 390 batchRows_Mixed0390B002 = true := by native_decide
theorem t128 : SemanticRoute.Enters reachableHybrid b128 := checked_of_batch batchOK_Mixed0390B002 0 rfl
end FifthStrict.CloudEntry.Mixed0390
