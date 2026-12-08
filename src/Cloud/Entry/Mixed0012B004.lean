import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0012
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b258 : Box := [(66026219018932111,75458536021636699),(0,56593902016227522),(56593902016227522,113187804032455044),(-43515148693940453,0),(0,17221764975064777),(-43515148693940453,0),(0,17221764975064777),(-10878787173485114,0),(-34443529950129554,0)]
def b259 : Box := [(56593902016227524,75458536021636699),(0,56593902016227522),(0,113187804032455044),(-43515148693940453,0),(17221764975064777,34443529950129554),(-43515148693940453,0),(0,17221764975064777),(-21757574346970227,0),(-34443529950129554,0)]
def b260 : Box := [(56593902016227524,75458536021636699),(0,56593902016227522),(0,113187804032455044),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(17221764975064777,34443529950129554),(-21757574346970227,0),(-34443529950129554,0)]
private def batchRows_Mixed0012B004 : List (Box × DirectRoute.IntegerPacket) := [(b258,⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩),(b259,⟨#[.fan [1,72057594037927936,5,4,0,9,1,3,0]],[9]⟩),(b260,⟨#[.fan [1,72057594037927936,4,1,7,8,0,0]],[9]⟩)]
private theorem batchOK_Mixed0012B004 : fastBatchCheck 12 batchRows_Mixed0012B004 = true := by native_decide
theorem t258 : SemanticRoute.Enters reachableHybrid b258 := checked_of_batch batchOK_Mixed0012B004 0 rfl
theorem t259 : SemanticRoute.Enters reachableHybrid b259 := checked_of_batch batchOK_Mixed0012B004 1 rfl
theorem t260 : SemanticRoute.Enters reachableHybrid b260 := checked_of_batch batchOK_Mixed0012B004 2 rfl
end FifthStrict.CloudEntry.Mixed0012
