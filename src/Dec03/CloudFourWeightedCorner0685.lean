import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0685
def c28714 : Cut := ⟨28714,[(70742377520284405,75458536021636699),(339563412097365133,360786125353450453),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-12916323731298583,-4305441243766195),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]⟩
def f28714 : AnnotatedLeaf := [⟨⟨30848552876628890,[0, 2, 10, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨29835944585263675,[0, 6, 2, 7, 10, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11373096576035369,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t28714 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (1,3) (.branch (1,0) .done .done) .done) .done))
def c28743 : Cut := ⟨28743,[(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(0,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-6458161865649292,0)]⟩
def f28743 : AnnotatedLeaf := [⟨⟨55823361455618362,[0, 6, 2, 1, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨12893181137936609,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩,⟨⟨3341051444372963,[0, 6, 2, 1, 5]⟩,.terminal⟩]
def t28743 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,1) .done (.branch (1,3) .done .done)) .done))
def c28783 : Cut := ⟨28783,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,14148475504056880),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f28783 : AnnotatedLeaf := [⟨⟨14998420128804354,[0, 6, 2, 1, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨4254383970819491,[0, 6, 2, 1, 8, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨52804789938304089,[0, 6, 2, 1, 4, 5]⟩,(.rotate 1 .terminal)⟩]
def t28783 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,1) .done (.branch (1,3) .done .done)) .done))
def c28789 : Cut := ⟨28789,[(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f28789 : AnnotatedLeaf := [⟨⟨20788234788115577,[0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨27404113728137579,[0, 6, 2, 7, 1, 3, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨23865245521674779,[0, 6, 2, 7, 1, 3, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t28789 : CornerProof.Search := (.branch (0,1) (.branch (1,3) (.branch (0,0) (.branch (0,3) .done .done) .done) .done) .done)
def c28820 : Cut := ⟨28820,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f28820 : AnnotatedLeaf := [⟨⟨3341051444372963,[0, 6, 2, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨32010798778019433,[0, 6, 2, 1, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨36705743815535538,[0, 6, 2, 1, 3, 8, 4, 5]⟩,(.rotate 1 .terminal)⟩]
def t28820 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,1) (.branch (1,3) .done .done) .done) .done))
def c28890 : Cut := ⟨28890,[(61310060517579817,66026219018932111),(367860363105478894,396157314113592655),(222838489188895868,226375608064910089),(-21757574346970227,-5439393586742557),(-6458161865649292,-4305441243766195),(-16318180760227671,-5439393586742557),(-14610921625838925,-8610882487532389),(-1359848396685640,0),(2152720621883097,4305441243766194)]⟩
def f28890 : AnnotatedLeaf := [⟨⟨31739035651775615,[6, 7, 1, 9, 10, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨19964126115546398,[10, 0, 2, 12, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨20354432270605922,[10, 0, 5, 2, 1, 9, 8]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t28890 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (0,1) .done (.branch (1,0) .done .done))) .done)
def c28923 : Cut := ⟨28923,[(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(0,7074237752028440),(-23117422743655867,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-12916323731298583,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]⟩
def f28923 : AnnotatedLeaf := [⟨⟨13543234081314952,[4, 0, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26088018036570088,[2, 10, 1, 7, 12, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32426341920042894,[4, 5, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t28923 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (2,1) (.branch (1,3) .done .done) .done)) .done)
def c29030 : Cut := ⟨29030,[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,10611356628042660),(14278408165199210,14958332363542030),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9191405126411729),(1359848396685639,5439393586742556),(-4305441243766195,0)]⟩
def f29030 : AnnotatedLeaf := [⟨⟨16716150024240345,[0, 2, 1, 3, 7]⟩,.terminal⟩,⟨⟨38218508046458465,[0, 8, 5, 1, 3, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨17122935967229125,[0, 5, 1, 3, 7]⟩,.terminal⟩]
def t29030 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (0,1) (.branch (0,0) .done .done) .done)) .done)
def cuts : List Cut := [c28714,c28743,c28783,c28789,c28820,c28890,c28923,c29030]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28714,t28714,c28714.box),(f28743,t28743,c28743.box),(f28783,t28783,c28783.box),(f28789,t28789,c28789.box),(f28820,t28820,c28820.box),(f28890,t28890,c28890.box),(f28923,t28923,c28923.box),(f29030,t29030,c29030.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28714 : FifthStrict.CornerKernel.rawCheck f28714 t28714 c28714.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28714 : StrictCut c28714 := physical c28714 f28714 t28714 check28714
theorem check28743 : FifthStrict.CornerKernel.rawCheck f28743 t28743 c28743.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28743 : StrictCut c28743 := physical c28743 f28743 t28743 check28743
theorem check28783 : FifthStrict.CornerKernel.rawCheck f28783 t28783 c28783.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28783 : StrictCut c28783 := physical c28783 f28783 t28783 check28783
theorem check28789 : FifthStrict.CornerKernel.rawCheck f28789 t28789 c28789.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28789 : StrictCut c28789 := physical c28789 f28789 t28789 check28789
theorem check28820 : FifthStrict.CornerKernel.rawCheck f28820 t28820 c28820.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28820 : StrictCut c28820 := physical c28820 f28820 t28820 check28820
theorem check28890 : FifthStrict.CornerKernel.rawCheck f28890 t28890 c28890.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28890 : StrictCut c28890 := physical c28890 f28890 t28890 check28890
theorem check28923 : FifthStrict.CornerKernel.rawCheck f28923 t28923 c28923.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28923 : StrictCut c28923 := physical c28923 f28923 t28923 check28923
theorem check29030 : FifthStrict.CornerKernel.rawCheck f29030 t29030 c29030.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29030 : StrictCut c29030 := physical c29030 f29030 t29030 check29030
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28714
  · exact area28743
  · exact area28783
  · exact area28789
  · exact area28820
  · exact area28890
  · exact area28923
  · exact area29030
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0685
