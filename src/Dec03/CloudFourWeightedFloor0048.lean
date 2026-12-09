import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0048
def c6463 : Cut := ⟨6463,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6463 : AnnotatedLeaf := [⟨⟨38725932291411594,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨33331661746516341,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t6463 : CornerProof.Search := .done
def c6478 : Cut := ⟨6478,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-6799241983428197,-5439393586742557),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f6478 : AnnotatedLeaf := [⟨⟨533174602643335,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨71524419435284600,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t6478 : CornerProof.Search := .done
def c6501 : Cut := ⟨6501,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f6501 : AnnotatedLeaf := [⟨⟨41371313926323737,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨30686280111604198,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩]
def t6501 : CornerProof.Search := .done
def c6514 : Cut := ⟨6514,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6514 : AnnotatedLeaf := [⟨⟨36068622386497602,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35988971651430333,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal)))⟩]
def t6514 : CornerProof.Search := .done
def c6526 : Cut := ⟨6526,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6526 : AnnotatedLeaf := [⟨⟨8016917936830835,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨64040676101097100,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6526 : CornerProof.Search := .done
def c6536 : Cut := ⟨6536,[(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(-13598483966856393,-12238635570170754),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f6536 : AnnotatedLeaf := [⟨⟨53247036215952468,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨18810557821975467,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t6536 : CornerProof.Search := .done
def c6537 : Cut := ⟨6537,[(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(-13598483966856393,-12238635570170754),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f6537 : AnnotatedLeaf := [⟨⟨53247036215952468,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨18810557821975467,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t6537 : CornerProof.Search := .done
def c6540 : Cut := ⟨6540,[(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f6540 : AnnotatedLeaf := [⟨⟨49147099123099585,[0, 2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22910494914828350,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t6540 : CornerProof.Search := .done
def c6541 : Cut := ⟨6541,[(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f6541 : AnnotatedLeaf := [⟨⟨49147099123099585,[0, 2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨22910494914828350,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t6541 : CornerProof.Search := .done
def c6548 : Cut := ⟨6548,[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(36043929113711,2152720621883097)]⟩
def f6548 : AnnotatedLeaf := [⟨⟨53289934263411068,[7, 0, 2, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18767659774516867,[7, 0, 2, 10, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩]
def t6548 : CornerProof.Search := .done
def c6591 : Cut := ⟨6591,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,14148475504056880),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6591 : AnnotatedLeaf := [⟨⟨48012785123058746,[0, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24044808914869189,[0, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t6591 : CornerProof.Search := .done
def c6611 : Cut := ⟨6611,[(71921417145622478,72510936958291515),(343542670832881130,343984810692382908),(0,3537118876014220),(16318180760227669,16998104958570488),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12704579608914370,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f6611 : AnnotatedLeaf := [⟨⟨24197483824540811,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨47860110213387124,[0, 9, 6, 2, 7, 10, 11, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t6611 : CornerProof.Search := .done
def c6612 : Cut := ⟨6612,[(71921417145622478,72510936958291515),(343542670832881130,343984810692382908),(0,3537118876014220),(16998104958570488,17678029156913308),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12690292749744470,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f6612 : AnnotatedLeaf := [⟨⟨29320968920628153,[0, 6, 2, 7, 10, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨42736625117299782,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t6612 : CornerProof.Search := .done
def c6614 : Cut := ⟨6614,[(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-9149062643003164),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6614 : AnnotatedLeaf := [⟨⟨41107988095823413,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30949605942104522,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t6614 : CornerProof.Search := .done
def c6615 : Cut := ⟨6615,[(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6615 : AnnotatedLeaf := [⟨⟨34500960068750564,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨37556633969177371,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t6615 : CornerProof.Search := .done
def c6616 : Cut := ⟨6616,[(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6616 : AnnotatedLeaf := [⟨⟨34500960068750564,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨37556633969177371,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t6616 : CornerProof.Search := .done
def c6617 : Cut := ⟨6617,[(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6617 : AnnotatedLeaf := [⟨⟨34500960068750564,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨37556633969177371,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t6617 : CornerProof.Search := .done
def c6618 : Cut := ⟨6618,[(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6618 : AnnotatedLeaf := [⟨⟨34500960068750564,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨37556633969177371,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t6618 : CornerProof.Search := .done
def cuts : List Cut := [c6463,c6478,c6501,c6514,c6526,c6536,c6537,c6540,c6541,c6548,c6591,c6611,c6612,c6614,c6615,c6616,c6617,c6618]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6463,t6463,c6463.box),(f6478,t6478,c6478.box),(f6501,t6501,c6501.box),(f6514,t6514,c6514.box),(f6526,t6526,c6526.box),(f6536,t6536,c6536.box),(f6537,t6537,c6537.box),(f6540,t6540,c6540.box),(f6541,t6541,c6541.box),(f6548,t6548,c6548.box),(f6591,t6591,c6591.box),(f6611,t6611,c6611.box),(f6612,t6612,c6612.box),(f6614,t6614,c6614.box),(f6615,t6615,c6615.box),(f6616,t6616,c6616.box),(f6617,t6617,c6617.box),(f6618,t6618,c6618.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6463 : FifthStrict.CornerKernel.rawCheck f6463 t6463 c6463.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6463 : StrictCut c6463 := physical c6463 f6463 t6463 check6463
theorem check6478 : FifthStrict.CornerKernel.rawCheck f6478 t6478 c6478.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6478 : StrictCut c6478 := physical c6478 f6478 t6478 check6478
theorem check6501 : FifthStrict.CornerKernel.rawCheck f6501 t6501 c6501.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6501 : StrictCut c6501 := physical c6501 f6501 t6501 check6501
theorem check6514 : FifthStrict.CornerKernel.rawCheck f6514 t6514 c6514.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6514 : StrictCut c6514 := physical c6514 f6514 t6514 check6514
theorem check6526 : FifthStrict.CornerKernel.rawCheck f6526 t6526 c6526.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6526 : StrictCut c6526 := physical c6526 f6526 t6526 check6526
theorem check6536 : FifthStrict.CornerKernel.rawCheck f6536 t6536 c6536.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6536 : StrictCut c6536 := physical c6536 f6536 t6536 check6536
theorem check6537 : FifthStrict.CornerKernel.rawCheck f6537 t6537 c6537.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6537 : StrictCut c6537 := physical c6537 f6537 t6537 check6537
theorem check6540 : FifthStrict.CornerKernel.rawCheck f6540 t6540 c6540.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6540 : StrictCut c6540 := physical c6540 f6540 t6540 check6540
theorem check6541 : FifthStrict.CornerKernel.rawCheck f6541 t6541 c6541.box = true := check_of_batch batchCheckOK 8 rfl
theorem area6541 : StrictCut c6541 := physical c6541 f6541 t6541 check6541
theorem check6548 : FifthStrict.CornerKernel.rawCheck f6548 t6548 c6548.box = true := check_of_batch batchCheckOK 9 rfl
theorem area6548 : StrictCut c6548 := physical c6548 f6548 t6548 check6548
theorem check6591 : FifthStrict.CornerKernel.rawCheck f6591 t6591 c6591.box = true := check_of_batch batchCheckOK 10 rfl
theorem area6591 : StrictCut c6591 := physical c6591 f6591 t6591 check6591
theorem check6611 : FifthStrict.CornerKernel.rawCheck f6611 t6611 c6611.box = true := check_of_batch batchCheckOK 11 rfl
theorem area6611 : StrictCut c6611 := physical c6611 f6611 t6611 check6611
theorem check6612 : FifthStrict.CornerKernel.rawCheck f6612 t6612 c6612.box = true := check_of_batch batchCheckOK 12 rfl
theorem area6612 : StrictCut c6612 := physical c6612 f6612 t6612 check6612
theorem check6614 : FifthStrict.CornerKernel.rawCheck f6614 t6614 c6614.box = true := check_of_batch batchCheckOK 13 rfl
theorem area6614 : StrictCut c6614 := physical c6614 f6614 t6614 check6614
theorem check6615 : FifthStrict.CornerKernel.rawCheck f6615 t6615 c6615.box = true := check_of_batch batchCheckOK 14 rfl
theorem area6615 : StrictCut c6615 := physical c6615 f6615 t6615 check6615
theorem check6616 : FifthStrict.CornerKernel.rawCheck f6616 t6616 c6616.box = true := check_of_batch batchCheckOK 15 rfl
theorem area6616 : StrictCut c6616 := physical c6616 f6616 t6616 check6616
theorem check6617 : FifthStrict.CornerKernel.rawCheck f6617 t6617 c6617.box = true := check_of_batch batchCheckOK 16 rfl
theorem area6617 : StrictCut c6617 := physical c6617 f6617 t6617 check6617
theorem check6618 : FifthStrict.CornerKernel.rawCheck f6618 t6618 c6618.box = true := check_of_batch batchCheckOK 17 rfl
theorem area6618 : StrictCut c6618 := physical c6618 f6618 t6618 check6618
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6463
  · exact area6478
  · exact area6501
  · exact area6514
  · exact area6526
  · exact area6536
  · exact area6537
  · exact area6540
  · exact area6541
  · exact area6548
  · exact area6591
  · exact area6611
  · exact area6612
  · exact area6614
  · exact area6615
  · exact area6616
  · exact area6617
  · exact area6618
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0048
