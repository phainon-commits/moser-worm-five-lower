import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0497
def c27439 : Cut := ⟨27439,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]⟩
def f27439 : AnnotatedLeaf := [⟨⟨17277383277541297,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3541236880155146,[0, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨51238973880231491,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27439 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
def c27445 : Cut := ⟨27445,[(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,16318180760227669),(8997152984980224,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]⟩
def f27445 : AnnotatedLeaf := [⟨⟨36908857311651452,[0, 9, 6, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2767882499137975,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32380854227138507,[0, 9, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t27445 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) (.branch (2,0) .done .done) .done))
def c27449 : Cut := ⟨27449,[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f27449 : AnnotatedLeaf := [⟨⟨13178271316197742,[4, 0, 5, 6, 1, 11, 7]⟩,(.rotate 2 .terminal)⟩,⟨⟨18557606771807130,[4, 9, 2, 1, 11, 7]⟩,(.rotate 2 .terminal)⟩,⟨⟨40321715949923062,[4, 0, 5, 6, 10, 1, 7]⟩,(.rotate 1 .terminal)⟩]
def t27449 : CornerProof.Search := (.branch (1,0) (.branch (0,1) (.branch (0,0) .done .done) .done) .done)
def c27613 : Cut := ⟨27613,[(56593902016227524,66026219018932111),(141484755040568805,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14655818550956136,-12916323731298583),(-21757574346970227,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]⟩
def f27613 : AnnotatedLeaf := [⟨⟨64872443106029,[0, 9, 2, 10, 1, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨35963275697223626,[0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨36029445897598279,[2, 10, 1, 11, 4, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t27613 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) .done (.branch (2,3) .done .done)))
def c27616 : Cut := ⟨27616,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]⟩
def f27616 : AnnotatedLeaf := [⟨⟨41081265609132042,[11, 0, 5, 1, 7]⟩,.terminal⟩,⟨⟨767309469453329,[11, 8, 5, 1, 7, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨30209018959342563,[11, 5, 1, 7, 0]⟩,.terminal⟩]
def t27616 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (2,3) .done .done)))
def c27793 : Cut := ⟨27793,[(0,4716158501352293),(120262041784483484,141484755040568805),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,10878787173485113),(4341929768235120,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]⟩
def f27793 : AnnotatedLeaf := [⟨⟨23365352208182089,[0, 9, 10, 3, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5805125580219355,[0, 9, 3, 1, 4]⟩,.terminal⟩,⟨⟨42887116249526490,[0, 9, 2, 3, 1, 4]⟩,.terminal⟩]
def t27793 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (2,0) .done .done) .done))
def c27936 : Cut := ⟨27936,[(66026219018932111,70742377520284405),(215764251436867428,219301370312881648),(3537118876014220,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f27936 : AnnotatedLeaf := [⟨⟨11026009124727914,[0, 9, 7, 2, 10, 1, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨31230083713771287,[0, 7, 2, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29801501199428734,[0, 9, 7, 2, 10, 11, 6]⟩,(.rotate 4 .terminal)⟩]
def t27936 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done))
def c28080 : Cut := ⟨28080,[(58362461454234633,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f28080 : AnnotatedLeaf := [⟨⟨25611131800447119,[5, 0, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15697933114345255,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨30748529123135561,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t28080 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done))
def cuts : List Cut := [c27439,c27445,c27449,c27613,c27616,c27793,c27936,c28080]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27439,t27439,c27439.box),(f27445,t27445,c27445.box),(f27449,t27449,c27449.box),(f27613,t27613,c27613.box),(f27616,t27616,c27616.box),(f27793,t27793,c27793.box),(f27936,t27936,c27936.box),(f28080,t28080,c28080.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27439 : FifthStrict.CornerKernel.rawCheck f27439 t27439 c27439.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27439 : StrictCut c27439 := physical c27439 f27439 t27439 check27439
theorem check27445 : FifthStrict.CornerKernel.rawCheck f27445 t27445 c27445.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27445 : StrictCut c27445 := physical c27445 f27445 t27445 check27445
theorem check27449 : FifthStrict.CornerKernel.rawCheck f27449 t27449 c27449.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27449 : StrictCut c27449 := physical c27449 f27449 t27449 check27449
theorem check27613 : FifthStrict.CornerKernel.rawCheck f27613 t27613 c27613.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27613 : StrictCut c27613 := physical c27613 f27613 t27613 check27613
theorem check27616 : FifthStrict.CornerKernel.rawCheck f27616 t27616 c27616.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27616 : StrictCut c27616 := physical c27616 f27616 t27616 check27616
theorem check27793 : FifthStrict.CornerKernel.rawCheck f27793 t27793 c27793.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27793 : StrictCut c27793 := physical c27793 f27793 t27793 check27793
theorem check27936 : FifthStrict.CornerKernel.rawCheck f27936 t27936 c27936.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27936 : StrictCut c27936 := physical c27936 f27936 t27936 check27936
theorem check28080 : FifthStrict.CornerKernel.rawCheck f28080 t28080 c28080.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28080 : StrictCut c28080 := physical c28080 f28080 t28080 check28080
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27439
  · exact area27445
  · exact area27449
  · exact area27613
  · exact area27616
  · exact area27793
  · exact area27936
  · exact area28080
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0497
