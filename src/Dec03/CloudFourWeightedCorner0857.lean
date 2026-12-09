import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0857
def c2777 : Cut := ⟨2777,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(1768559438007110,12379916066049770),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,-1076360310941549)]⟩
def f2777 : AnnotatedLeaf := [⟨⟨16522239219631797,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8558985311269579,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9087790197295267,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨24613295341470811,[4, 0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13275283968260479,[2, 7, 10, 1, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t2777 : CornerProof.Search := (.branch (2,3) (.branch (2,2) (.branch (0,0) .done (.branch (0,3) (.branch (1,0) .done .done) .done)) .done) .done)
def c2805 : Cut := ⟨2805,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-11558711371827934,-10878787173485114),(-11839963420357035,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f2805 : AnnotatedLeaf := [⟨⟨14345936885408659,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3630518328838366,[0, 9, 6, 2, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22300881039968829,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2411489818366837,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29368767965345242,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal)))⟩]
def t2805 : CornerProof.Search := (.branch (0,1) .done (.branch (0,0) (.branch (0,3) .done (.branch (1,0) .done (.branch (1,1) .done .done))) .done))
def c3191 : Cut := ⟨3191,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3191 : AnnotatedLeaf := [⟨⟨817996582539459,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6715410430726049,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14301967053296339,[0, 9, 6, 2, 7, 1, 3, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨30739142715511927,[0, 6, 2, 7, 10, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19483077255854159,[0, 9, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t3191 : CornerProof.Search := (.branch (2,0) (.branch (1,3) (.branch (0,1) (.branch (0,3) .done (.branch (1,0) .done .done)) .done) .done) .done)
def c3280 : Cut := ⟨3280,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f3280 : AnnotatedLeaf := [⟨⟨5722336875324586,[6, 2, 10, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨11650456692188033,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨35537974952254390,[2, 7, 10, 1, 11, 8, 4, 0, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨7497874613513997,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨11648950904646928,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t3280 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (1,0) .done (.branch (2,3) (.branch (1,1) .done .done) .done))) .done)
def c3543 : Cut := ⟨3543,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,1768559438007110),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f3543 : AnnotatedLeaf := [⟨⟨13311717526096871,[0, 6, 2, 7, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨14278624802619912,[12, 0, 6, 2, 10, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨6303218084817415,[6, 2, 7, 1, 12, 0]⟩,.terminal⟩,⟨⟨23132868708387531,[0, 6, 2, 7, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨15031164916006204,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t3543 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (1,3) (.branch (0,1) .done (.branch (1,1) .done .done)) .done)))
def c3607 : Cut := ⟨3607,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f3607 : AnnotatedLeaf := [⟨⟨4012360887132571,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7061235072697990,[0, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2197702863191649,[0, 6, 2, 7, 11, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5636540281726565,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨53149754933179158,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t3607 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (0,1) (.branch (0,0) .done (.branch (1,0) .done .done)) .done) .done))
def c3707 : Cut := ⟨3707,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f3707 : AnnotatedLeaf := [⟨⟨5238604164207147,[0, 6, 2, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨14896291243449736,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4720195747849252,[0, 6, 2, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨34902221788350020,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12300281094071778,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩]
def t3707 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) (.branch (0,3) (.branch (1,0) .done .done) .done) .done)) .done)
def c4112 : Cut := ⟨4112,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f4112 : AnnotatedLeaf := [⟨⟨2649455485698125,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨8013680108914015,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨48396604846014768,[0, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3112153222206641,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9885700375094384,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t4112 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (1,1) (.branch (2,1) .done (.branch (0,3) .done .done)) .done)))
def cuts : List Cut := [c2777,c2805,c3191,c3280,c3543,c3607,c3707,c4112]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2777,t2777,c2777.box),(f2805,t2805,c2805.box),(f3191,t3191,c3191.box),(f3280,t3280,c3280.box),(f3543,t3543,c3543.box),(f3607,t3607,c3607.box),(f3707,t3707,c3707.box),(f4112,t4112,c4112.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2777 : FifthStrict.CornerKernel.rawCheck f2777 t2777 c2777.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2777 : StrictCut c2777 := physical c2777 f2777 t2777 check2777
theorem check2805 : FifthStrict.CornerKernel.rawCheck f2805 t2805 c2805.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2805 : StrictCut c2805 := physical c2805 f2805 t2805 check2805
theorem check3191 : FifthStrict.CornerKernel.rawCheck f3191 t3191 c3191.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3191 : StrictCut c3191 := physical c3191 f3191 t3191 check3191
theorem check3280 : FifthStrict.CornerKernel.rawCheck f3280 t3280 c3280.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3280 : StrictCut c3280 := physical c3280 f3280 t3280 check3280
theorem check3543 : FifthStrict.CornerKernel.rawCheck f3543 t3543 c3543.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3543 : StrictCut c3543 := physical c3543 f3543 t3543 check3543
theorem check3607 : FifthStrict.CornerKernel.rawCheck f3607 t3607 c3607.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3607 : StrictCut c3607 := physical c3607 f3607 t3607 check3607
theorem check3707 : FifthStrict.CornerKernel.rawCheck f3707 t3707 c3707.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3707 : StrictCut c3707 := physical c3707 f3707 t3707 check3707
theorem check4112 : FifthStrict.CornerKernel.rawCheck f4112 t4112 c4112.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4112 : StrictCut c4112 := physical c4112 f4112 t4112 check4112
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2777
  · exact area2805
  · exact area3191
  · exact area3280
  · exact area3543
  · exact area3607
  · exact area3707
  · exact area4112
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0857
