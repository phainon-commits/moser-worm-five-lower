import Dec03.NativePartition
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native455a1b9
def bxb7_9 : Box := [(37729268010818349,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
def tgb7_9 : Plan := (.split 0 (.reject (.plain [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩])) (.split 1 (.reject (.plain [⟨⟨72057594037927936,[0, 8, 1, 6]⟩,.terminal⟩])) (.reject (.corner [⟨⟨36338961187539968,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨22340706617782528,[0, 2, 1, 5, 6]⟩,.terminal⟩,⟨⟨11689897697452544,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨1688028535152896,[7, 2, 1, 6]⟩,.terminal⟩] (.branch (1,1) .done .done)))))
theorem okb7_9 : valid tgb7_9 bxb7_9 = true := by decide +kernel
#print axioms okb7_9
end FifthStrict.Native455a1b9
