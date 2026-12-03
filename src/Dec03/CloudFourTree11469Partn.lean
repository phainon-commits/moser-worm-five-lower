import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree11469
def cn0 : Cut := ⟨11469,[(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,14148475504056880),(-19717801751941769,-19037877553598949),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-6458161865649292,-3229080932824646)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨11453164523557166,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7462866005881860,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5813206627638912,[4, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19437575921210776,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22699873394345386,[4, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5190907565293832,[4, 0, 6, 2, 7, 1, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn100 : Cut := ⟨11469,[(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(-19717801751941769,-19037877553598949),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-3229080932824646,0)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨11089477381498927,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7225887972111348,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5628612361115325,[4, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18820349440198904,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21979054963518438,[4, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2288137953955416,[4, 0, 6, 2, 7, 1, 11, 12]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5026073965529575,[4, 0, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def tn100 : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn10100 : Cut := ⟨11469,[(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,3537118876014220),(-19717801751941769,-19037877553598949),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-3229080932824646,-1614540466412323)]⟩
def fn10100 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def tn10100 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (1,1) .done (.branch (2,0) (.branch (2,3) .done .done) .done))) .done)
theorem checkn10100 : CornerKernel.rawCheck fn10100 tn10100 cn10100.box = true := by decide +kernel
theorem arean10100 : StrictCut cn10100 := physical cn10100 fn10100 tn10100 checkn10100
def cn10101 : Cut := ⟨11469,[(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-3229080932824646,-1614540466412323)]⟩
def fn10101 : AnnotatedLeaf := [⟨⟨11089477381498927,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7225887972111348,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5628612361115325,[4, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18820349440198904,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21979054963518438,[4, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2288137953955416,[4, 0, 6, 2, 7, 1, 11, 12]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5026073965529575,[4, 0, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def tn10101 : CornerProof.Search := .done
theorem checkn10101 : CornerKernel.rawCheck fn10101 tn10101 cn10101.box = true := by decide +kernel
theorem arean10101 : StrictCut cn10101 := physical cn10101 fn10101 tn10101 checkn10101
def cn1010 : Cut := ⟨11469,[(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(-19717801751941769,-19037877553598949),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-3229080932824646,-1614540466412323)]⟩
theorem splitn1010 : WormCoverage.split cn1010.box 2 (3537118876014220) = some (cn10100.box,cn10101.box) := by decide +kernel
theorem arean1010 : StrictCut cn1010 :=
  CloudFourSplit.join cn1010 cn10100 cn10101 2 (3537118876014220) splitn1010 arean10100 arean10101
def cn1011 : Cut := ⟨11469,[(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(-19717801751941769,-19037877553598949),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-1614540466412323,0)]⟩
def fn1011 : AnnotatedLeaf := [⟨⟨11089477381498927,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7225887972111348,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 2 4 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5628612361115325,[4, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18820349440198904,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21979054963518438,[4, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2288137953955416,[4, 0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5026073965529575,[4, 0, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def tn1011 : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn1011 : CornerKernel.rawCheck fn1011 tn1011 cn1011.box = true := by decide +kernel
theorem arean1011 : StrictCut cn1011 := physical cn1011 fn1011 tn1011 checkn1011
def cn101 : Cut := ⟨11469,[(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(-19717801751941769,-19037877553598949),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-3229080932824646,0)]⟩
theorem splitn101 : WormCoverage.split cn101.box 8 (-1614540466412323) = some (cn1010.box,cn1011.box) := by decide +kernel
theorem arean101 : StrictCut cn101 :=
  CloudFourSplit.join cn101 cn1010 cn1011 8 (-1614540466412323) splitn101 arean1010 arean1011
def cn10 : Cut := ⟨11469,[(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(-19717801751941769,-19037877553598949),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-3229080932824646,0)]⟩
theorem splitn10 : WormCoverage.split cn10.box 7 (-2719696793371279) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 7 (-2719696793371279) splitn10 arean100 arean101
def cn11 : Cut := ⟨11469,[(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-3229080932824646,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨11089477381498927,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7225887972111348,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5628612361115325,[4, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18820349440198904,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21979054963518438,[4, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2288137953955416,[4, 0, 6, 2, 7, 1, 11, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5026073965529575,[4, 0, 6, 2, 7, 1, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done .done))
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨11469,[(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,14148475504056880),(-19717801751941769,-19037877553598949),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-3229080932824646,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 2 (7074237752028440) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 2 (7074237752028440) splitn1 arean10 arean11
def cn : Cut := ⟨11469,[(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,14148475504056880),(-19717801751941769,-19037877553598949),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-6458161865649292,0)]⟩
theorem splitn : WormCoverage.split cn.box 8 (-3229080932824646) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (-3229080932824646) splitn arean0 arean1
end FifthStrict.CloudFourTree11469
