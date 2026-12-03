import Dec03.NativePartition
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb1_1 : Box := [(0,18864634005409174),(169781706048682566,198078657056796327),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def tgb1_1 : Plan := (.reject (.plain [⟨⟨72057594037927936,[0, 8, 1, 6]⟩,.terminal⟩]))
theorem okb1_1 : valid tgb1_1 bxb1_1 = true := by decide +kernel
#print axioms okb1_1
end FifthStrict.Native449a1b84
