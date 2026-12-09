import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0492
def c21463 : Cut := ⟨21463,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f21463 : AnnotatedLeaf := [⟨⟨38416651442083207,[9, 2, 7, 1, 4, 12]⟩,.terminal⟩,⟨⟨2647078951539705,[9, 2, 7, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨30993863644305023,[0, 6, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t21463 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (1,1) .done .done)))
def c21641 : Cut := ⟨21641,[(64847179393594037,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21641 : AnnotatedLeaf := [⟨⟨35514523555582345,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨19626770618774517,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16916299863571073,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t21641 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)
def c25958 : Cut := ⟨25958,[(0,4716158501352293),(435065621749749076,436834181187756186),(0,7074237752028440),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f25958 : AnnotatedLeaf := [⟨⟨25241571315311051,[0, 2, 6, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8505317959646317,[9, 6, 10, 1, 7, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨38310704762970566,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t25958 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (0,3) .done .done)))
def c25962 : Cut := ⟨25962,[(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]⟩
def f25962 : AnnotatedLeaf := [⟨⟨44182052247170205,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6822811265833264,[0, 2, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21052730524924465,[4, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t25962 : CornerProof.Search := (.branch (0,3) (.branch (2,0) (.branch (0,0) .done .done) .done) .done)
def c26047 : Cut := ⟨26047,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-4329703756254704),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]⟩
def f26047 : AnnotatedLeaf := [⟨⟨29510582469048073,[2, 7, 10, 11, 1, 4, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨6929654512348159,[0, 9, 6, 2, 10, 11, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35617357056531703,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t26047 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))
def c26093 : Cut := ⟨26093,[(56593902016227524,58951981266903670),(339563412097365133,360786125353450453),(222838489188895868,226375608064910089),(-10878787173485114,0),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]⟩
def f26093 : AnnotatedLeaf := [⟨⟨28409032149778140,[10, 0, 6, 2, 1, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18910198486550361,[2, 7, 12, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24738363401599434,[0, 2, 7, 1, 8, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t26093 : CornerProof.Search := (.branch (1,3) (.branch (2,1) (.branch (2,3) .done .done) .done) .done)
def c26098 : Cut := ⟨26098,[(66026219018932111,70742377520284405),(339563412097365133,360786125353450453),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-12916323731298583,-8610882487532389),(0,10878787173485113),(-17090514949828453,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,0)]⟩
def f26098 : AnnotatedLeaf := [⟨⟨25996359361889981,[0, 2, 10, 11, 1, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16133467603094905,[0, 2, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29927767072943049,[2, 10, 11, 4, 0]⟩,.terminal⟩]
def t26098 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (0,0) .done .done) .done))
def c26143 : Cut := ⟨26143,[(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-10878787173485114),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f26143 : AnnotatedLeaf := [⟨⟨19486242529787463,[0, 5, 6, 10, 1, 11, 12, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25830579121417900,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26740772386722571,[0, 5, 10, 1, 11, 7, 12, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t26143 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (2,0) .done .done) .done))
def cuts : List Cut := [c21463,c21641,c25958,c25962,c26047,c26093,c26098,c26143]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21463,t21463,c21463.box),(f21641,t21641,c21641.box),(f25958,t25958,c25958.box),(f25962,t25962,c25962.box),(f26047,t26047,c26047.box),(f26093,t26093,c26093.box),(f26098,t26098,c26098.box),(f26143,t26143,c26143.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21463 : FifthStrict.CornerKernel.rawCheck f21463 t21463 c21463.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21463 : StrictCut c21463 := physical c21463 f21463 t21463 check21463
theorem check21641 : FifthStrict.CornerKernel.rawCheck f21641 t21641 c21641.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21641 : StrictCut c21641 := physical c21641 f21641 t21641 check21641
theorem check25958 : FifthStrict.CornerKernel.rawCheck f25958 t25958 c25958.box = true := check_of_batch batchCheckOK 2 rfl
theorem area25958 : StrictCut c25958 := physical c25958 f25958 t25958 check25958
theorem check25962 : FifthStrict.CornerKernel.rawCheck f25962 t25962 c25962.box = true := check_of_batch batchCheckOK 3 rfl
theorem area25962 : StrictCut c25962 := physical c25962 f25962 t25962 check25962
theorem check26047 : FifthStrict.CornerKernel.rawCheck f26047 t26047 c26047.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26047 : StrictCut c26047 := physical c26047 f26047 t26047 check26047
theorem check26093 : FifthStrict.CornerKernel.rawCheck f26093 t26093 c26093.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26093 : StrictCut c26093 := physical c26093 f26093 t26093 check26093
theorem check26098 : FifthStrict.CornerKernel.rawCheck f26098 t26098 c26098.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26098 : StrictCut c26098 := physical c26098 f26098 t26098 check26098
theorem check26143 : FifthStrict.CornerKernel.rawCheck f26143 t26143 c26143.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26143 : StrictCut c26143 := physical c26143 f26143 t26143 check26143
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21463
  · exact area21641
  · exact area25958
  · exact area25962
  · exact area26047
  · exact area26093
  · exact area26098
  · exact area26143
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0492
