import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree18640
def cn0 : Cut := ⟨18640,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,14148475504056880),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,0),(-6458161865649292,-3229080932824646)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done (.branch (1,3) .done .done)) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨18640,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,14148475504056880),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,0),(-3229080932824646,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨2403263216625046,[4, 0, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨54845861010374446,[4, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5414757450214201,[4, 6, 2, 7, 1, 11, 12]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9393712360714241,[4, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done (.branch (0,3) .done (.branch (0,0) .done (.branch (2,2) (.branch (1,0) .done .done) .done)))) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨18640,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,14148475504056880),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,0),(-6458161865649292,0)]⟩
theorem splitn : WormCoverage.split cn.box 8 (-3229080932824646) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (-3229080932824646) splitn arean0 arean1
end FifthStrict.CloudFourTree18640
