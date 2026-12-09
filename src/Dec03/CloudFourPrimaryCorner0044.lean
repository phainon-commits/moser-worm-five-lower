import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0044
def c2243 : Cut := ⟨2243,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-10763603109415486,-8817377934766878),(0,2719696793371278),(-2152720621883098,0)]⟩
def f2243 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t2243 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c2282 : Cut := ⟨2282,[(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8554694858005374),(5439393586742556,8159090380113834),(5672172761978321,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]⟩
def f2282 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 3, 1, 8, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩]
def t2282 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done .done))
def c2333 : Cut := ⟨2333,[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,7074237752028440),(16318180760227669,19037877553598947),(-10255202916408707,-8610882487532389),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,-74828208528686)]⟩
def f2333 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 3, 12]⟩,.terminal⟩]
def t2333 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c2334 : Cut := ⟨2334,[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,7074237752028440),(16318180760227669,19037877553598947),(-10255201475256826,-8610882487532389),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f2334 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 3, 12]⟩,.terminal⟩]
def t2334 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c2336 : Cut := ⟨2336,[(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-10607361348838987,-8610882487532389),(12238635570170752,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f2336 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩]
def t2336 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done .done))
def c2373 : Cut := ⟨2373,[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(13598483966856391,16318180760227669),(-4305441243766195,-896366205642327),(5439393586742556,8159090380113834),(0,2152720621883097)]⟩
def f2373 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩]
def t2373 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done .done) .done)
def c2420 : Cut := ⟨2420,[(0,4716158501352293),(367860363105478894,382008838609535774),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(2411594734223756,8074318583895885),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f2420 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t2420 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done .done) .done)
def c6504 : Cut := ⟨6504,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6504 : AnnotatedLeaf := [⟨⟨72057594037927936,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩]
def t6504 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done .done) .done)
def cuts : List Cut := [c2243,c2282,c2333,c2334,c2336,c2373,c2420,c6504]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2243,t2243,c2243.box),(f2282,t2282,c2282.box),(f2333,t2333,c2333.box),(f2334,t2334,c2334.box),(f2336,t2336,c2336.box),(f2373,t2373,c2373.box),(f2420,t2420,c2420.box),(f6504,t6504,c6504.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2243 : FifthStrict.CornerKernel.rawCheck f2243 t2243 c2243.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2243 : StrictCut c2243 := physical c2243 f2243 t2243 check2243
theorem check2282 : FifthStrict.CornerKernel.rawCheck f2282 t2282 c2282.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2282 : StrictCut c2282 := physical c2282 f2282 t2282 check2282
theorem check2333 : FifthStrict.CornerKernel.rawCheck f2333 t2333 c2333.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2333 : StrictCut c2333 := physical c2333 f2333 t2333 check2333
theorem check2334 : FifthStrict.CornerKernel.rawCheck f2334 t2334 c2334.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2334 : StrictCut c2334 := physical c2334 f2334 t2334 check2334
theorem check2336 : FifthStrict.CornerKernel.rawCheck f2336 t2336 c2336.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2336 : StrictCut c2336 := physical c2336 f2336 t2336 check2336
theorem check2373 : FifthStrict.CornerKernel.rawCheck f2373 t2373 c2373.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2373 : StrictCut c2373 := physical c2373 f2373 t2373 check2373
theorem check2420 : FifthStrict.CornerKernel.rawCheck f2420 t2420 c2420.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2420 : StrictCut c2420 := physical c2420 f2420 t2420 check2420
theorem check6504 : FifthStrict.CornerKernel.rawCheck f6504 t6504 c6504.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6504 : StrictCut c6504 := physical c6504 f6504 t6504 check6504
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2243
  · exact area2282
  · exact area2333
  · exact area2334
  · exact area2336
  · exact area2373
  · exact area2420
  · exact area6504
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0044
