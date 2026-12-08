import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0915
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b65 : Box := [(56593902016227524,75458536021636699),(424454265121706416,452751216129820178),(198078657056796327,226375608064910089),(-21757574346970227,0),(-17221764975064777,0),(-43515148693940453,0),(-17221764975064777,0),(0,21757574346970226),(17221764975064777,34443529950129554)]
def b66 : Box := [(56593902016227524,75458536021636699),(424454265121706416,452751216129820178),(198078657056796327,226375608064910089),(-43515148693940453,0),(-17221764975064777,0),(-43515148693940453,0),(-34443529950129554,0),(21757574346970226,43515148693940453),(0,34443529950129554)]
private def batchRows_Mixed0915B001 : List (Box × DirectRoute.IntegerPacket) := [(b65,⟨#[.fan [1,72057594037927936,4,2,1,10,0,0]],[9]⟩),(b66,⟨#[.fan [2,45849143029795584,5,0,2,12,9,4,0,26208451008132352,5,0,2,12,9,10,0]],[9]⟩)]
private theorem batchOK_Mixed0915B001 : fastBatchCheck 915 batchRows_Mixed0915B001 = true := by native_decide
theorem t65 : SemanticRoute.Enters reachableHybrid b65 := checked_of_batch batchOK_Mixed0915B001 0 rfl
theorem t66 : SemanticRoute.Enters reachableHybrid b66 := checked_of_batch batchOK_Mixed0915B001 1 rfl
end FifthStrict.CloudEntry.Mixed0915
