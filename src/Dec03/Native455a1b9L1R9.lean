import Dec03.Native455a1b9L1R6
import Dec03.Native455a1b9L7R9
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native455a1b9
def bxb1_9 : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
def tgb1_9 : Plan := .split 0 tgb1_6 tgb7_9
theorem okb1_9 : valid tgb1_9 bxb1_9 = true := Bool.and_eq_true_iff.mpr ⟨okb1_6,okb7_9⟩
end FifthStrict.Native455a1b9
