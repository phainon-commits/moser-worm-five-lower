import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0930
def c34827 : Cut := ⟨34827,[(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-16211584520215483,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f34827 : AnnotatedLeaf := [⟨⟨50443680700018344,[0, 5, 6, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8480735015542438,[0, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨13133178322367153,[0, 9, 2, 1, 11, 8, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t34827 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done (.branch (2,0) (.branch (0,1) (.branch (2,1) .done (.branch (1,1) .done .done)) .done) .done)) .done)
def c2554 : Cut := ⟨2554,[(0,4716158501352293),(113187804032455044,134410517288540364),(219301370312881648,226375608064910089),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(4305441243766194,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]⟩
def f2554 : AnnotatedLeaf := [⟨⟨4520667477324695,[4, 2, 3, 12, 1]⟩,.terminal⟩,⟨⟨28170124332054261,[2, 12, 1, 9, 4, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨26210700656136103,[2, 3, 12, 1, 9, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13156101572412874,[4, 2, 12, 1, 9]⟩,.terminal⟩]
def t2554 : CornerProof.Search := (.branch (0,0) .done (.branch (2,0) (.branch (0,3) (.branch (2,3) .done .done) (.branch (2,1) (.branch (0,1) .done .done) .done)) .done))
def c2883 : Cut := ⟨2883,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f2883 : AnnotatedLeaf := [⟨⟨531358967446361,[0, 6, 2, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22863713323339077,[0, 6, 2, 7, 11, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨13888102676672432,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34774419070470064,[0, 6, 2, 1, 3, 8, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t2883 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) (.branch (0,3) (.branch (1,1) (.branch (1,3) .done .done) .done) .done) .done)) .done)
def c3185 : Cut := ⟨3185,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f3185 : AnnotatedLeaf := [⟨⟨18616001309266745,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6496827610322073,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3912998436928257,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨43031766681410860,[0, 6, 2, 7, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t3185 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (0,1) (.branch (2,0) (.branch (1,1) .done (.branch (1,3) .done .done)) .done) .done) .done) .done)
def c3335 : Cut := ⟨3335,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f3335 : AnnotatedLeaf := [⟨⟨3509413652554612,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨24661757964571396,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨38193140891053353,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨5693281529748574,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t3335 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) .done .done)))) .done))
def c3469 : Cut := ⟨3469,[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f3469 : AnnotatedLeaf := [⟨⟨584336863504551,[2, 7, 1, 11, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3879605650814389,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13319067603549805,[2, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨54274583920059190,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t3469 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done (.branch (2,1) (.branch (1,3) (.branch (2,3) (.branch (0,0) .done .done) .done) .done) .done)))
def c3923 : Cut := ⟨3923,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f3923 : AnnotatedLeaf := [⟨⟨3888026081192853,[0, 6, 2, 10, 1, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨8506110881410318,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨7225865771146518,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨52437591304178245,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) .terminal))⟩]
def t3923 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (1,3) (.branch (0,3) .done (.branch (1,1) (.branch (0,1) .done .done) .done)) .done)) .done)
def c3924 : Cut := ⟨3924,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f3924 : AnnotatedLeaf := [⟨⟨3888026081192853,[0, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8506110881410318,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨7225865771146518,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨52437591304178245,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) .terminal))⟩]
def t3924 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (1,3) (.branch (0,3) .done (.branch (1,1) (.branch (0,1) .done .done) .done)) .done)) .done)
def cuts : List Cut := [c34827,c2554,c2883,c3185,c3335,c3469,c3923,c3924]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34827,t34827,c34827.box),(f2554,t2554,c2554.box),(f2883,t2883,c2883.box),(f3185,t3185,c3185.box),(f3335,t3335,c3335.box),(f3469,t3469,c3469.box),(f3923,t3923,c3923.box),(f3924,t3924,c3924.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34827 : FifthStrict.CornerKernel.rawCheck f34827 t34827 c34827.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34827 : StrictCut c34827 := physical c34827 f34827 t34827 check34827
theorem check2554 : FifthStrict.CornerKernel.rawCheck f2554 t2554 c2554.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2554 : StrictCut c2554 := physical c2554 f2554 t2554 check2554
theorem check2883 : FifthStrict.CornerKernel.rawCheck f2883 t2883 c2883.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2883 : StrictCut c2883 := physical c2883 f2883 t2883 check2883
theorem check3185 : FifthStrict.CornerKernel.rawCheck f3185 t3185 c3185.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3185 : StrictCut c3185 := physical c3185 f3185 t3185 check3185
theorem check3335 : FifthStrict.CornerKernel.rawCheck f3335 t3335 c3335.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3335 : StrictCut c3335 := physical c3335 f3335 t3335 check3335
theorem check3469 : FifthStrict.CornerKernel.rawCheck f3469 t3469 c3469.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3469 : StrictCut c3469 := physical c3469 f3469 t3469 check3469
theorem check3923 : FifthStrict.CornerKernel.rawCheck f3923 t3923 c3923.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3923 : StrictCut c3923 := physical c3923 f3923 t3923 check3923
theorem check3924 : FifthStrict.CornerKernel.rawCheck f3924 t3924 c3924.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3924 : StrictCut c3924 := physical c3924 f3924 t3924 check3924
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34827
  · exact area2554
  · exact area2883
  · exact area3185
  · exact area3335
  · exact area3469
  · exact area3923
  · exact area3924
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0930
