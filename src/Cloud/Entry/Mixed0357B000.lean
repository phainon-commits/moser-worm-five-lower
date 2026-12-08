import Cloud.Entry.MixedCore
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry.Mixed0357
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def b0 : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(0,113187804032455044),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0)]
private def batchRows_Mixed0357B000 : List (Box × DirectRoute.IntegerPacket) := [(b0,⟨#[.fan [1,72057594037927936,4,0,8,1,6,0],.cheap,.fan [1,72057594037927936,5,2,3,5,6,0,0],.fan [2,40559603755543808,5,9,10,1,6,0,0,31497990282384128,5,9,1,5,6,0,0],.fan [1,72057594037927936,5,2,3,1,4,0,0],.fan [1,72057594037927936,4,2,3,4,0,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,4,2,1,6,0,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,5,2,1,5,6,0,0]],[9,10,11,5,12,13,14,3,8,4,15,2,16,6,1,17,0,17,9,18,1,0,0]⟩)]
private theorem batchOK_Mixed0357B000 : fastBatchCheck 357 batchRows_Mixed0357B000 = true := by native_decide
theorem t0 : SemanticRoute.Enters reachableHybrid b0 := checked_of_batch batchOK_Mixed0357B000 0 rfl
end FifthStrict.CloudEntry.Mixed0357
