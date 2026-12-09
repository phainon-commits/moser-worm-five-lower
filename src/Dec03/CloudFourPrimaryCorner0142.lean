import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0142
def c2382 : Cut := ⟨2382,[(9432317002704587,14148475504056880),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(5919981710178516,6458161865649291),(0,2719696793371278),(8610882487532388,10649858035498796),(1359848396685639,2719696793371278),(2152720621883097,2690900777353871)]⟩
def f2382 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t2382 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (0,1) .done (.branch (2,3) .done .done))) .done)
def c2392 : Cut := ⟨2392,[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-4843621399236970,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-6019250413452987),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f2392 : AnnotatedLeaf := [⟨⟨72057594037927936,[5, 6, 2, 12, 1, 8, 10, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t2392 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) (.branch (2,3) .done (.branch (1,3) .done .done)) .done))
def c2400 : Cut := ⟨2400,[(57772941641565597,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(1614540466412322,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(101364138109093,4305441243766194)]⟩
def f2400 : AnnotatedLeaf := [⟨⟨72057594037927936,[11, 6, 2, 12, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t2400 : CornerProof.Search := (.branch (2,1) .done (.branch (0,0) (.branch (1,0) .done (.branch (2,0) .done .done)) .done))
def c2405 : Cut := ⟨2405,[(0,4716158501352293),(424454265121706416,438602740625763297),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(0,5439393586742556),(3164386183745513,8610882487532388)]⟩
def f2405 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t2405 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,0) (.branch (2,1) .done .done) .done)) .done)
def c4032 : Cut := ⟨4032,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,19037877553598947),(-8072702332061615,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f4032 : AnnotatedLeaf := [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩]
def t4032 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (0,1) (.branch (0,0) .done .done) .done) .done))
def c4033 : Cut := ⟨4033,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,19037877553598947),(-8072702332061615,-7534522176590841),(12238635570170752,13598483966856391),(-10377207231754024,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-153488439908309)]⟩
def f4033 : AnnotatedLeaf := [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩]
def t4033 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (0,1) (.branch (0,0) .done .done) .done) .done))
def c4044 : Cut := ⟨4044,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8072702332061615,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f4044 : AnnotatedLeaf := [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩]
def t4044 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (0,1) (.branch (0,0) .done .done) .done) .done))
def c4045 : Cut := ⟨4045,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8072702332061615,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f4045 : AnnotatedLeaf := [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩]
def t4045 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (0,1) (.branch (0,0) .done .done) .done) .done))
def cuts : List Cut := [c2382,c2392,c2400,c2405,c4032,c4033,c4044,c4045]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2382,t2382,c2382.box),(f2392,t2392,c2392.box),(f2400,t2400,c2400.box),(f2405,t2405,c2405.box),(f4032,t4032,c4032.box),(f4033,t4033,c4033.box),(f4044,t4044,c4044.box),(f4045,t4045,c4045.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2382 : FifthStrict.CornerKernel.rawCheck f2382 t2382 c2382.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2382 : StrictCut c2382 := physical c2382 f2382 t2382 check2382
theorem check2392 : FifthStrict.CornerKernel.rawCheck f2392 t2392 c2392.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2392 : StrictCut c2392 := physical c2392 f2392 t2392 check2392
theorem check2400 : FifthStrict.CornerKernel.rawCheck f2400 t2400 c2400.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2400 : StrictCut c2400 := physical c2400 f2400 t2400 check2400
theorem check2405 : FifthStrict.CornerKernel.rawCheck f2405 t2405 c2405.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2405 : StrictCut c2405 := physical c2405 f2405 t2405 check2405
theorem check4032 : FifthStrict.CornerKernel.rawCheck f4032 t4032 c4032.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4032 : StrictCut c4032 := physical c4032 f4032 t4032 check4032
theorem check4033 : FifthStrict.CornerKernel.rawCheck f4033 t4033 c4033.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4033 : StrictCut c4033 := physical c4033 f4033 t4033 check4033
theorem check4044 : FifthStrict.CornerKernel.rawCheck f4044 t4044 c4044.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4044 : StrictCut c4044 := physical c4044 f4044 t4044 check4044
theorem check4045 : FifthStrict.CornerKernel.rawCheck f4045 t4045 c4045.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4045 : StrictCut c4045 := physical c4045 f4045 t4045 check4045
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2382
  · exact area2392
  · exact area2400
  · exact area2405
  · exact area4032
  · exact area4033
  · exact area4044
  · exact area4045
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0142
