import Dec03.Native449a1b84L1R20
import Dec03.Native449a1b84L21R21
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb1_21 : Box := [(0,37729268010818349),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def tgb1_21 : Plan := .split 0 tgb1_20 tgb21_21
theorem okb1_21 : valid tgb1_21 bxb1_21 = true := Bool.and_eq_true_iff.mpr ⟨okb1_20,okb21_21⟩
end FifthStrict.Native449a1b84
