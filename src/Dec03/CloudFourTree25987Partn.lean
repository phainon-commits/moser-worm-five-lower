import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree25987
def cn0 : Cut := ⟨25987,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2039772595028460,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2690900777353872)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨3144584976221257,[0, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5268518447294947,[0, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14660288730520161,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨34988755860076518,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13995446023815050,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (0,0) .done (.branch (1,1) (.branch (1,3) .done (.branch (1,0) (.branch (0,3) .done .done) .done)) .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨25987,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2039772595028460,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2690900777353872,-1076360310941549)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨3144584976221257,[0, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5268518447294947,[0, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14660288730520161,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨34988755860076518,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13995446023815050,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (0,0) .done .done)
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨25987,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2039772595028460,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2690900777353872,-1076360310941549)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨3144584976221257,[0, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5268518447294947,[0, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14660288730520161,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨34988755860076518,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13995446023815050,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (0,0) .done (.branch (1,1) (.branch (0,3) .done .done) .done))
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨25987,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2039772595028460,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2690900777353872,-1076360310941549)]⟩
theorem splitn1 : WormCoverage.split cn1.box 2 (7074237752028440) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 2 (7074237752028440) splitn1 arean10 arean11
def cn : Cut := ⟨25987,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2039772595028460,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 8 (-2690900777353872) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (-2690900777353872) splitn arean0 arean1
end FifthStrict.CloudFourTree25987
