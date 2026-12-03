import Dec03.NativePartition
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb21_21 : Box := [(18864634005409174,37729268010818349),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def tgb21_21 : Plan := (.reject (.plain [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩]))
theorem okb21_21 : valid tgb21_21 bxb21_21 = true := by decide +kernel
#print axioms okb21_21
end FifthStrict.Native449a1b84
