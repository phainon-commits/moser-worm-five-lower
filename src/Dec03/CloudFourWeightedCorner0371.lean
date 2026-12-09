import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0371
def c6607 : Cut := ⟨6607,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6607 : AnnotatedLeaf := [⟨⟨9754073334640353,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨24050653218091229,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19265283321989710,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 3 9 true (.side 7 true) (.cut 2 6 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨498431601332384,[0, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18489152561874257,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t6607 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done .done))
def c6707 : Cut := ⟨6707,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6707 : AnnotatedLeaf := [⟨⟨7056826307921200,[4, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨30536707167777429,[4, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2660998607871386,[4, 9, 2, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18268214917565336,[4, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13534847036792582,[4, 9, 6, 2, 7, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩]
def t6707 : CornerProof.Search := (.branch (2,3) (.branch (0,0) .done .done) .done)
def c6915 : Cut := ⟨6915,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f6915 : AnnotatedLeaf := [⟨⟨14119363814574599,[0, 2, 7, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24107056227766824,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18161749371760518,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6764138225772693,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8905286398053299,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6915 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def c7110 : Cut := ⟨7110,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21526569950275616,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7110 : AnnotatedLeaf := [⟨⟨9402049721968517,[8, 10, 1, 11, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14292083921928473,[8, 5, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6785429443371050,[0, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32573098339596958,[2, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9004932611062934,[8, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t7110 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done .done) .done)
def c7114 : Cut := ⟨7114,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8764071167849500),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7114 : AnnotatedLeaf := [⟨⟨19611981374058985,[9, 2, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4192945360299745,[9, 2, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5171532307158298,[0, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨465290872682460,[9, 8, 10, 1, 4]⟩,.terminal⟩,⟨⟨42615844123728446,[0, 8, 5, 10, 1, 6, 4]⟩,.terminal⟩]
def t7114 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def c7118 : Cut := ⟨7118,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-15353660320416449,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7118 : AnnotatedLeaf := [⟨⟨4082356917487431,[2, 1, 11, 12, 0, 7]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4209047066242131,[9, 8, 5, 1, 11, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨49824948130573458,[8, 10, 1, 11, 6, 4, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6513372905117682,[4, 9, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7427869018507231,[2, 10, 1, 12, 0, 7]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t7118 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) .done)
def c7130 : Cut := ⟨7130,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7130 : AnnotatedLeaf := [⟨⟨11546952443639517,[8, 5, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5315239932167035,[9, 8, 5, 10, 1, 4]⟩,.terminal⟩,⟨⟨30394811869127175,[0, 8, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22786786126366874,[9, 2, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2013803666627333,[0, 7, 2, 1, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t7130 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def c7131 : Cut := ⟨7131,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-9310198555366717),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7131 : AnnotatedLeaf := [⟨⟨20645592292358434,[9, 2, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11121560809071532,[0, 8, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23510978227832138,[8, 10, 1, 6, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨7361888106004246,[0, 8, 5, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9417574602661583,[9, 8, 5, 10, 1, 6, 12]⟩,.terminal⟩]
def t7131 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def cuts : List Cut := [c6607,c6707,c6915,c7110,c7114,c7118,c7130,c7131]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6607,t6607,c6607.box),(f6707,t6707,c6707.box),(f6915,t6915,c6915.box),(f7110,t7110,c7110.box),(f7114,t7114,c7114.box),(f7118,t7118,c7118.box),(f7130,t7130,c7130.box),(f7131,t7131,c7131.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6607 : FifthStrict.CornerKernel.rawCheck f6607 t6607 c6607.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6607 : StrictCut c6607 := physical c6607 f6607 t6607 check6607
theorem check6707 : FifthStrict.CornerKernel.rawCheck f6707 t6707 c6707.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6707 : StrictCut c6707 := physical c6707 f6707 t6707 check6707
theorem check6915 : FifthStrict.CornerKernel.rawCheck f6915 t6915 c6915.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6915 : StrictCut c6915 := physical c6915 f6915 t6915 check6915
theorem check7110 : FifthStrict.CornerKernel.rawCheck f7110 t7110 c7110.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7110 : StrictCut c7110 := physical c7110 f7110 t7110 check7110
theorem check7114 : FifthStrict.CornerKernel.rawCheck f7114 t7114 c7114.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7114 : StrictCut c7114 := physical c7114 f7114 t7114 check7114
theorem check7118 : FifthStrict.CornerKernel.rawCheck f7118 t7118 c7118.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7118 : StrictCut c7118 := physical c7118 f7118 t7118 check7118
theorem check7130 : FifthStrict.CornerKernel.rawCheck f7130 t7130 c7130.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7130 : StrictCut c7130 := physical c7130 f7130 t7130 check7130
theorem check7131 : FifthStrict.CornerKernel.rawCheck f7131 t7131 c7131.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7131 : StrictCut c7131 := physical c7131 f7131 t7131 check7131
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6607
  · exact area6707
  · exact area6915
  · exact area7110
  · exact area7114
  · exact area7118
  · exact area7130
  · exact area7131
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0371
