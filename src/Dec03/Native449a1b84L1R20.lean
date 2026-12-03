import Dec03.Native449a1b84L1R1
import Dec03.Native449a1b84L2R20
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb1_20 : Box := [(0,18864634005409174),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def tgb1_20 : Plan := .split 1 tgb1_1 tgb2_20
theorem okb1_20 : valid tgb1_20 bxb1_20 = true := Bool.and_eq_true_iff.mpr ⟨okb1_1,okb2_20⟩
end FifthStrict.Native449a1b84
