import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0153
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b65 : Box := [(56593902016227524,75458536021636699),(56593902016227522,113187804032455044),(169781706048682566,226375608064910089),(-43515148693940453,0),(8610882487532388,17221764975064777),(-21757574346970227,0),(-17221764975064777,0),(0,43515148693940453),(-34443529950129554,0)]
def b66 : Box := [(56593902016227524,75458536021636699),(56593902016227522,113187804032455044),(169781706048682566,226375608064910089),(-43515148693940453,0),(17221764975064777,34443529950129554),(-43515148693940453,0),(-17221764975064777,0),(0,43515148693940453),(-34443529950129554,0)]
private def batchRows_Mixed0153B001 : List (Box × DirectRoute.IntegerPacket) := [(b65,⟨#[.fan [1,72057594037927936,5,4,0,5,1,3,0]],[9]⟩),(b66,⟨#[.fan [1,72057594037927936,4,4,0,5,1,0]],[9]⟩)]
private theorem batchOK_Mixed0153B001 : fastBatchCheck 153 batchRows_Mixed0153B001 = true := by native_decide
theorem t65 : SemanticRoute.Enters reachableHybrid b65 := checked_of_batch batchOK_Mixed0153B001 0 rfl
theorem t66 : SemanticRoute.Enters reachableHybrid b66 := checked_of_batch batchOK_Mixed0153B001 1 rfl
end FifthStrict.CloudEntry.Mixed0153
