import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0091
def c2188 : Cut := ⟨2188,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-11791111974479021,-8610882487532389),(-16318180760227671,-10878787173485114),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def f2188 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t2188 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (0,0) .done .done) .done))
def c2196 : Cut := ⟨2196,[(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(4079545190056917,4759469388399736),(-4305441243766195,0)]⟩
def f2196 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2196 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def c2200 : Cut := ⟨2200,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-11760139458833699,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-6996342021120067,-6458161865649292)]⟩
def f2200 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t2200 : CornerProof.Search := (.branch (1,0) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)
def c2212 : Cut := ⟨2212,[(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(1359848396685639,2039772595028458),(0,2152720621883097)]⟩
def f2212 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t2212 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done .done) .done))
def c2266 : Cut := ⟨2266,[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4574531321501583,-4305441243766195)]⟩
def f2266 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t2266 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
def c2267 : Cut := ⟨2267,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f2267 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t2267 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)
def c2284 : Cut := ⟨2284,[(16506554754733027,17685594380071100),(374934600857507334,382008838609535774),(0,7074237752028440),(13598483966856391,16318180760227669),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]⟩
def f2284 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t2284 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) .done (.branch (0,0) .done .done)))
def c2295 : Cut := ⟨2295,[(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,11558711371827932),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f2295 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t2295 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done .done)) .done)
def cuts : List Cut := [c2188,c2196,c2200,c2212,c2266,c2267,c2284,c2295]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2188,t2188,c2188.box),(f2196,t2196,c2196.box),(f2200,t2200,c2200.box),(f2212,t2212,c2212.box),(f2266,t2266,c2266.box),(f2267,t2267,c2267.box),(f2284,t2284,c2284.box),(f2295,t2295,c2295.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2188 : FifthStrict.CornerKernel.rawCheck f2188 t2188 c2188.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2188 : StrictCut c2188 := physical c2188 f2188 t2188 check2188
theorem check2196 : FifthStrict.CornerKernel.rawCheck f2196 t2196 c2196.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2196 : StrictCut c2196 := physical c2196 f2196 t2196 check2196
theorem check2200 : FifthStrict.CornerKernel.rawCheck f2200 t2200 c2200.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2200 : StrictCut c2200 := physical c2200 f2200 t2200 check2200
theorem check2212 : FifthStrict.CornerKernel.rawCheck f2212 t2212 c2212.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2212 : StrictCut c2212 := physical c2212 f2212 t2212 check2212
theorem check2266 : FifthStrict.CornerKernel.rawCheck f2266 t2266 c2266.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2266 : StrictCut c2266 := physical c2266 f2266 t2266 check2266
theorem check2267 : FifthStrict.CornerKernel.rawCheck f2267 t2267 c2267.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2267 : StrictCut c2267 := physical c2267 f2267 t2267 check2267
theorem check2284 : FifthStrict.CornerKernel.rawCheck f2284 t2284 c2284.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2284 : StrictCut c2284 := physical c2284 f2284 t2284 check2284
theorem check2295 : FifthStrict.CornerKernel.rawCheck f2295 t2295 c2295.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2295 : StrictCut c2295 := physical c2295 f2295 t2295 check2295
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2188
  · exact area2196
  · exact area2200
  · exact area2212
  · exact area2266
  · exact area2267
  · exact area2284
  · exact area2295
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0091
