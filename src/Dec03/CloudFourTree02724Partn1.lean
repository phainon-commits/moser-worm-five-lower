import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree02724
def cn1 : Cut := ⟨2724,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-3229080932824646,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨2056316137970356,[4, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 4 7 true (.side 1 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨8545494841174482,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 2 4 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2175115763997230,[4, 9, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24493907245686136,[4, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16948885045119849,[4, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6339811309007072,[4, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11498063694972808,[4, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (0,0) .done (.branch (2,3) (.branch (1,0) .done (.branch (0,3) .done .done)) .done))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
end FifthStrict.CloudFourTree02724
