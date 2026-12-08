import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0016
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b385 : Box := [(56593902016227524,75458536021636699),(0,56593902016227522),(0,56593902016227522),(-21757574346970227,0),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0),(21757574346970226,43515148693940453),(-34443529950129554,0)]
def b386 : Box := [(56593902016227524,75458536021636699),(0,56593902016227522),(56593902016227522,113187804032455044),(-43515148693940453,0),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0),(0,43515148693940453),(-34443529950129554,0)]
private def batchRows_Mixed0016B006 : List (Box × DirectRoute.IntegerPacket) := [(b385,⟨#[.fan [4,58122935211098624,5,0,2,10,11,4,0,1172627778882304,5,0,5,2,1,4,0,10115823625524736,5,0,2,10,1,4,0,2646207422422272,4,0,9,10,7,0]],[9]⟩),(b386,⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩)]
private theorem batchOK_Mixed0016B006 : fastBatchCheck 16 batchRows_Mixed0016B006 = true := by native_decide
theorem t385 : SemanticRoute.Enters reachableHybrid b385 := checked_of_batch batchOK_Mixed0016B006 0 rfl
theorem t386 : SemanticRoute.Enters reachableHybrid b386 := checked_of_batch batchOK_Mixed0016B006 1 rfl
end FifthStrict.CloudEntry.Mixed0016
