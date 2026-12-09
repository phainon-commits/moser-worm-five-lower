import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0670
def c9387 : Cut := ⟨9387,[(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8341792409797002),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f9387 : AnnotatedLeaf := [⟨⟨8959906054334048,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14356804467626271,[0, 9, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨48740883515967615,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t9387 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (2,0) .done .done))))
def c9419 : Cut := ⟨9419,[(14148475504056880,16506554754733027),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8641213690590773,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)]⟩
def f9419 : AnnotatedLeaf := [⟨⟨31127145261347652,[9, 2, 6, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13796975616833118,[9, 2, 6, 10, 1, 4, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27133473159747164,[8, 9, 2, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t9419 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (1,0) (.branch (1,1) .done .done) .done)))
def c9441 : Cut := ⟨9441,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f9441 : AnnotatedLeaf := [⟨⟨4192056601934881,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27132336811489186,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨40733200624503868,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9441 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) (.branch (2,0) .done (.branch (1,3) .done .done)) .done))
def c9480 : Cut := ⟨9480,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9480 : AnnotatedLeaf := [⟨⟨21630411068179763,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21135027719247965,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨29292155250500207,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t9480 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (1,3) .done .done))) .done)
def c9495 : Cut := ⟨9495,[(0,4716158501352293),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f9495 : AnnotatedLeaf := [⟨⟨12290498771277971,[4, 7, 12, 0, 8, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11856686907069326,[4, 7, 12, 9, 8, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨47910408359580637,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t9495 : CornerProof.Search := (.branch (0,3) (.branch (2,3) .done (.branch (1,0) .done (.branch (1,3) .done .done))) .done)
def c9681 : Cut := ⟨9681,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9196312969141653),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f9681 : AnnotatedLeaf := [⟨⟨8206315990497570,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨47302953042008115,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨16548325005422249,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t9681 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (2,0) .done .done))))
def c10024 : Cut := ⟨10024,[(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f10024 : AnnotatedLeaf := [⟨⟨7336275457712522,[9, 2, 8, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12355687559577515,[0, 2, 8, 10, 1, 4, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨52365631020637897,[0, 2, 8, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t10024 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (1,3) (.branch (1,0) .done .done) .done)))
def c10148 : Cut := ⟨10148,[(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]⟩
def f10148 : AnnotatedLeaf := [⟨⟨39922883435933813,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18731245109081830,[0, 9, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13403465492912292,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t10148 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done (.branch (2,0) (.branch (1,0) .done .done) .done)))
def cuts : List Cut := [c9387,c9419,c9441,c9480,c9495,c9681,c10024,c10148]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9387,t9387,c9387.box),(f9419,t9419,c9419.box),(f9441,t9441,c9441.box),(f9480,t9480,c9480.box),(f9495,t9495,c9495.box),(f9681,t9681,c9681.box),(f10024,t10024,c10024.box),(f10148,t10148,c10148.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9387 : FifthStrict.CornerKernel.rawCheck f9387 t9387 c9387.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9387 : StrictCut c9387 := physical c9387 f9387 t9387 check9387
theorem check9419 : FifthStrict.CornerKernel.rawCheck f9419 t9419 c9419.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9419 : StrictCut c9419 := physical c9419 f9419 t9419 check9419
theorem check9441 : FifthStrict.CornerKernel.rawCheck f9441 t9441 c9441.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9441 : StrictCut c9441 := physical c9441 f9441 t9441 check9441
theorem check9480 : FifthStrict.CornerKernel.rawCheck f9480 t9480 c9480.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9480 : StrictCut c9480 := physical c9480 f9480 t9480 check9480
theorem check9495 : FifthStrict.CornerKernel.rawCheck f9495 t9495 c9495.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9495 : StrictCut c9495 := physical c9495 f9495 t9495 check9495
theorem check9681 : FifthStrict.CornerKernel.rawCheck f9681 t9681 c9681.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9681 : StrictCut c9681 := physical c9681 f9681 t9681 check9681
theorem check10024 : FifthStrict.CornerKernel.rawCheck f10024 t10024 c10024.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10024 : StrictCut c10024 := physical c10024 f10024 t10024 check10024
theorem check10148 : FifthStrict.CornerKernel.rawCheck f10148 t10148 c10148.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10148 : StrictCut c10148 := physical c10148 f10148 t10148 check10148
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9387
  · exact area9419
  · exact area9441
  · exact area9480
  · exact area9495
  · exact area9681
  · exact area10024
  · exact area10148
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0670
