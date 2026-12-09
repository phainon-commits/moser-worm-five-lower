import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0205
def c2302 : Cut := ⟨2302,[(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(0,3537118876014220),(19037877553598947,21757574346970226),(-12559485878711479,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]⟩
def f2302 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t2302 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) (.branch (0,0) (.branch (2,3) .done (.branch (2,1) (.branch (0,1) .done .done) .done)) .done) .done))
def c2318 : Cut := ⟨2318,[(67794778456939221,68384298269608258),(343984810692382908,344869090411386463),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8341792409797002),(12238635570170752,13598483966856391),(-9956332876209325,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2202184557310432)]⟩
def f2318 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t2318 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (1,3) (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done) .done)) .done)
def c2328 : Cut := ⟨2328,[(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(5439393586742556,6119317785085375),(-1076360310941549,-538180155470775)]⟩
def f2328 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t2328 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,3) .done (.branch (2,0) .done .done))) .done)) .done)
def c2332 : Cut := ⟨2332,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-3767261088295421,-3498171010560034),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f2332 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2332 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (1,3) (.branch (0,3) .done (.branch (2,1) .done (.branch (0,1) .done .done))) .done)) .done)
def c2368 : Cut := ⟨2368,[(74279496396298625,75458536021636699),(351943328163414903,352827607882418458),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f2368 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 11, 1, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t2368 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (2,0) (.branch (0,1) .done (.branch (1,1) .done (.branch (1,3) .done .done))) .done)) .done)
def c2384 : Cut := ⟨2384,[(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f2384 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t2384 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (2,1) .done (.branch (1,0) (.branch (0,1) (.branch (0,0) .done .done) .done) .done))))
def c2385 : Cut := ⟨2385,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(224607048626902978,226375608064910089),(-4079545190056918,-2719696793371279),(-4305441243766195,-4036351166030808),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f2385 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 11, 6, 2, 12, 1, 3, 8, 4, 10]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t2385 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done (.branch (1,1) .done .done)) .done)) .done))
def c2406 : Cut := ⟨2406,[(0,4716158501352293),(424454265121706416,438602740625763297),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(1212771821638809,8610882487532388)]⟩
def f2406 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 6, 12, 1, 7, 8, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t2406 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (0,3) (.branch (0,1) .done (.branch (1,1) .done .done)) .done)) .done))
def cuts : List Cut := [c2302,c2318,c2328,c2332,c2368,c2384,c2385,c2406]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2302,t2302,c2302.box),(f2318,t2318,c2318.box),(f2328,t2328,c2328.box),(f2332,t2332,c2332.box),(f2368,t2368,c2368.box),(f2384,t2384,c2384.box),(f2385,t2385,c2385.box),(f2406,t2406,c2406.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2302 : FifthStrict.CornerKernel.rawCheck f2302 t2302 c2302.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2302 : StrictCut c2302 := physical c2302 f2302 t2302 check2302
theorem check2318 : FifthStrict.CornerKernel.rawCheck f2318 t2318 c2318.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2318 : StrictCut c2318 := physical c2318 f2318 t2318 check2318
theorem check2328 : FifthStrict.CornerKernel.rawCheck f2328 t2328 c2328.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2328 : StrictCut c2328 := physical c2328 f2328 t2328 check2328
theorem check2332 : FifthStrict.CornerKernel.rawCheck f2332 t2332 c2332.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2332 : StrictCut c2332 := physical c2332 f2332 t2332 check2332
theorem check2368 : FifthStrict.CornerKernel.rawCheck f2368 t2368 c2368.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2368 : StrictCut c2368 := physical c2368 f2368 t2368 check2368
theorem check2384 : FifthStrict.CornerKernel.rawCheck f2384 t2384 c2384.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2384 : StrictCut c2384 := physical c2384 f2384 t2384 check2384
theorem check2385 : FifthStrict.CornerKernel.rawCheck f2385 t2385 c2385.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2385 : StrictCut c2385 := physical c2385 f2385 t2385 check2385
theorem check2406 : FifthStrict.CornerKernel.rawCheck f2406 t2406 c2406.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2406 : StrictCut c2406 := physical c2406 f2406 t2406 check2406
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2302
  · exact area2318
  · exact area2328
  · exact area2332
  · exact area2368
  · exact area2384
  · exact area2385
  · exact area2406
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0205
