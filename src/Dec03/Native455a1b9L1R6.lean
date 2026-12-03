import Dec03.NativePartition
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native455a1b9
def bxb1_6 : Box := [(0,37729268010818349),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
def tgb1_6 : Plan := (.split 0 (.split 1 (.reject (.plain [⟨⟨72057594037927936,[0, 8, 1, 6]⟩,.terminal⟩])) (.split 4 (.reject (.plain [⟨⟨72057594037927936,[0, 2, 3, 1, 5]⟩,.terminal⟩])) (.split 4 (.reject (.plain [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩])) (.split 3 (.reject (.plain [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩])) (.reject (.plain [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩])))))) (.reject (.plain [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩])))
theorem okb1_6 : valid tgb1_6 bxb1_6 = true := by decide +kernel
#print axioms okb1_6
end FifthStrict.Native455a1b9
