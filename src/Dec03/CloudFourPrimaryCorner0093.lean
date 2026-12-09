import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0093
def c2381 : Cut := ⟨2381,[(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9795961134630542),(8159090380113834,10878787173485113),(10908687472131151,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]⟩
def f2381 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 1, 3, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t2381 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) (.branch (1,0) .done .done) .done))
def c2383 : Cut := ⟨2383,[(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(10763603109415485,11959131548801019),(0,1359848396685639),(2152720621883097,3229080932824645)]⟩
def f2383 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t2383 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)
def c2386 : Cut := ⟨2386,[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6432777416421611,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5313160211203152),(-10878787173485114,-5439393586742557),(0,2152720621883097)]⟩
def f2386 : AnnotatedLeaf := [⟨⟨72057594037927936,[11, 6, 2, 1, 8, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t2386 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) (.branch (0,0) .done .done) .done))
def c2389 : Cut := ⟨2389,[(56593902016227524,75458536021636699),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-10878787173485114,-5772096468782596),(-6458161865649292,-4305441243766195),(-16039179520720336,-10878787173485114),(-12705286493911882,-8610882487532389),(-10477829897220468,0),(2152720621883097,4042466333748836)]⟩
def f2389 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 1, 10]⟩,.terminal⟩]
def t2389 : CornerProof.Search := (.branch (0,3) (.branch (0,0) (.branch (1,0) .done .done) .done) .done)
def c2397 : Cut := ⟨2397,[(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-16629468845895579,-10878787173485114),(-14069428262194286,-9538020168132672),(-10878787173485114,0),(2152720621883097,4305441243766194)]⟩
def f2397 : AnnotatedLeaf := [⟨⟨72057594037927936,[11, 0, 5, 6, 2, 1, 9, 10]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t2397 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)
def c2402 : Cut := ⟨2402,[(0,1179039625338073),(431528502873734856,438602740625763297),(221069929750888758,222838489188895868),(-21757574346970227,-19037877553598949),(8610882487532388,10870289421420221),(-21757574346970227,-16318180760227671),(10378971922232012,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]⟩
def f2402 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 6, 1, 9, 4, 8, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t2402 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)
def c2410 : Cut := ⟨2410,[(0,4716158501352293),(438602740625763297,452751216129820178),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(0,5439393586742556),(3290206669271079,8610882487532388)]⟩
def f2410 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 7, 8]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def t2410 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done .done)) .done)
def c2414 : Cut := ⟨2414,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(223722768907899423,224607048626902978),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1614540466412324)]⟩
def f2414 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t2414 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)
def cuts : List Cut := [c2381,c2383,c2386,c2389,c2397,c2402,c2410,c2414]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2381,t2381,c2381.box),(f2383,t2383,c2383.box),(f2386,t2386,c2386.box),(f2389,t2389,c2389.box),(f2397,t2397,c2397.box),(f2402,t2402,c2402.box),(f2410,t2410,c2410.box),(f2414,t2414,c2414.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2381 : FifthStrict.CornerKernel.rawCheck f2381 t2381 c2381.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2381 : StrictCut c2381 := physical c2381 f2381 t2381 check2381
theorem check2383 : FifthStrict.CornerKernel.rawCheck f2383 t2383 c2383.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2383 : StrictCut c2383 := physical c2383 f2383 t2383 check2383
theorem check2386 : FifthStrict.CornerKernel.rawCheck f2386 t2386 c2386.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2386 : StrictCut c2386 := physical c2386 f2386 t2386 check2386
theorem check2389 : FifthStrict.CornerKernel.rawCheck f2389 t2389 c2389.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2389 : StrictCut c2389 := physical c2389 f2389 t2389 check2389
theorem check2397 : FifthStrict.CornerKernel.rawCheck f2397 t2397 c2397.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2397 : StrictCut c2397 := physical c2397 f2397 t2397 check2397
theorem check2402 : FifthStrict.CornerKernel.rawCheck f2402 t2402 c2402.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2402 : StrictCut c2402 := physical c2402 f2402 t2402 check2402
theorem check2410 : FifthStrict.CornerKernel.rawCheck f2410 t2410 c2410.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2410 : StrictCut c2410 := physical c2410 f2410 t2410 check2410
theorem check2414 : FifthStrict.CornerKernel.rawCheck f2414 t2414 c2414.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2414 : StrictCut c2414 := physical c2414 f2414 t2414 check2414
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2381
  · exact area2383
  · exact area2386
  · exact area2389
  · exact area2397
  · exact area2402
  · exact area2410
  · exact area2414
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0093
