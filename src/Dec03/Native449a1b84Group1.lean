import Dec03.NativePartition
import Dec03.Native449a1b84Group0

open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb36_44 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,226375608064910089),(0,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-21757574346970227,0),(-34443529950129554,0)]
def tgb36_44 : Plan := .split 6 tgb36_36 tgb37_44
theorem okb36_44 : valid tgb36_44 bxb36_44 = true := Bool.and_eq_true_iff.mpr ⟨okb36_36,okb37_44⟩
end FifthStrict.Native449a1b84

open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb35_44 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,226375608064910089),(0,21757574346970226),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,-8610882487532389),(-21757574346970227,0),(-34443529950129554,0)]
def tgb35_44 : Plan := .split 5 tgb35_35 tgb36_44
theorem okb35_44 : valid tgb35_44 bxb35_44 = true := Bool.and_eq_true_iff.mpr ⟨okb35_35,okb36_44⟩
end FifthStrict.Native449a1b84

open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb45_51 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,226375608064910089),(0,21757574346970226),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,0),(-34443529950129554,0)]
def tgb45_51 : Plan := (.split 1 (.split 6 (.reject (.plain [⟨⟨72057594037927936,[7, 8, 1, 6, 0]⟩,.terminal⟩])) (.split 5 (.reject (.plain [⟨⟨72057594037927936,[7, 8, 1, 6, 0]⟩,.terminal⟩])) (.split 6 (.reject (.plain [⟨⟨72057594037927936,[7, 8, 1, 6, 0]⟩,.terminal⟩])) (.split 8 (.reject (.plain [⟨⟨72057594037927936,[11, 12, 1, 6]⟩,.terminal⟩])) (.split 1 (.reject (.plain [⟨⟨72057594037927936,[7, 8, 1, 6, 0]⟩,.terminal⟩])) (.reject (.corner [⟨⟨42866024860790528,[7, 8, 1, 6, 0]⟩,.terminal⟩,⟨⟨13618779561012992,[2, 1, 3, 6, 0]⟩,.terminal⟩,⟨⟨15572789616124416,[0, 2, 1, 4]⟩,.terminal⟩] (.branch (0,0) .done .done)))))))) (.reject (.plain [⟨⟨72057594037927936,[8, 1, 5, 6, 0, 7]⟩,.terminal⟩])))
theorem okb45_51 : valid tgb45_51 bxb45_51 = true := by decide +kernel
#print axioms okb45_51
end FifthStrict.Native449a1b84

open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb52_52 : Box := [(56593902016227524,75458536021636699),(198078657056796327,205152894808824767),(169781706048682566,226375608064910089),(0,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,0),(-34443529950129554,0)]
def tgb52_52 : Plan := (.reject (.plain [⟨⟨72057594037927936,[0, 8, 1, 6]⟩,.terminal⟩]))
theorem okb52_52 : valid tgb52_52 bxb52_52 = true := by decide +kernel
#print axioms okb52_52
end FifthStrict.Native449a1b84

open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb53_53 : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(169781706048682566,226375608064910089),(0,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,0),(-34443529950129554,-17221764975064777)]
def tgb53_53 : Plan := (.reject (.plain [⟨⟨57226522647408640,[11, 12, 1, 6, 0]⟩,.terminal⟩,⟨⟨14831071390519296,[6, 0, 7, 12, 9, 1]⟩,.terminal⟩]))
theorem okb53_53 : valid tgb53_53 bxb53_53 = true := by decide +kernel
#print axioms okb53_53
end FifthStrict.Native449a1b84

open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb54_54 : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(169781706048682566,226375608064910089),(0,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,0),(-17221764975064777,0)]
def tgb54_54 : Plan := (.reject (.plain [⟨⟨72057594037927936,[0, 2, 1, 6]⟩,.terminal⟩]))
theorem okb54_54 : valid tgb54_54 bxb54_54 = true := by decide +kernel
#print axioms okb54_54
end FifthStrict.Native449a1b84

open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb55_55 : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(169781706048682566,198078657056796327),(0,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,0),(-17221764975064777,0)]
def tgb55_55 : Plan := (.reject (.plain [⟨⟨133576623997696,[11, 7, 12, 1, 6]⟩,.terminal⟩,⟨⟨3789462662213120,[0, 12, 1, 6]⟩,.terminal⟩,⟨⟨45575747202096896,[0, 8, 1, 6, 10]⟩,.terminal⟩,⟨⟨22558807549620224,[6, 0, 7, 8, 9, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩]))
theorem okb55_55 : valid tgb55_55 bxb55_55 = true := by decide +kernel
#print axioms okb55_55
end FifthStrict.Native449a1b84

open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb56_63 : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(198078657056796327,226375608064910089),(0,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(-21757574346970227,0),(-17221764975064777,0)]
def tgb56_63 : Plan := (.split 5 (.reject (.plain [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩])) (.split 6 (.split 5 (.reject (.plain [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩])) (.split 5 (.reject (.plain [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩])) (.keep 59))) (.split 5 (.reject (.corner [⟨⟨45782388536139264,[7, 8, 12, 1, 6, 10, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨6204234682931456,[8, 1, 6, 10, 0, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20070970818857216,[1, 6, 10, 11, 7, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done .done))) (.split 5 (.reject (.plain [⟨⟨2490937186716672,[11, 8, 1, 6, 10]⟩,.terminal⟩,⟨⟨20427767215702016,[10, 11, 7, 8, 1, 5, 6]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2085438169219072,[7, 8, 12, 1, 5, 6, 10, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨47053451466290176,[7, 8, 12, 1, 6, 10, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩])) (.split 8 (.reject (.plain [⟨⟨72057594037927936,[11, 8, 12, 1, 6]⟩,.terminal⟩])) (.keep 63))))))
theorem okb56_63 : valid tgb56_63 bxb56_63 = true := by decide +kernel
#print axioms okb56_63
end FifthStrict.Native449a1b84

open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb64_66 : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(198078657056796327,226375608064910089),(0,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-4305441243766195,0),(-21757574346970227,0),(-17221764975064777,-8610882487532389)]
def tgb64_66 : Plan := (.split 2 (.split 8 (.reject (.plain [⟨⟨72057594037927936,[12, 1, 6, 0]⟩,.terminal⟩])) (.reject (.plain [⟨⟨72057594037927936,[11, 8, 12, 1, 6]⟩,.terminal⟩]))) (.reject (.corner [⟨⟨72057594037927936,[11, 8, 12, 1, 6]⟩,.terminal⟩] (.branch (2,1) .done .done))))
theorem okb64_66 : valid tgb64_66 bxb64_66 = true := by decide +kernel
#print axioms okb64_66
end FifthStrict.Native449a1b84

open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb67_67 : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(198078657056796327,226375608064910089),(0,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def tgb67_67 : Plan := (.reject (.plain [⟨⟨39601003325676544,[11, 8, 1, 6, 10]⟩,.terminal⟩,⟨⟨20258145815853824,[11, 7, 8, 1, 6]⟩,.terminal⟩,⟨⟨3275590587437312,[0, 8, 1, 6, 10]⟩,.terminal⟩,⟨⟨8922854308960256,[0, 2, 1, 6]⟩,.terminal⟩]))
theorem okb67_67 : valid tgb67_67 bxb67_67 = true := by decide +kernel
#print axioms okb67_67
end FifthStrict.Native449a1b84
