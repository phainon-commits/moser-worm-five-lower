import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0645
def c26664 : Cut := ⟨26664,[(61310060517579817,63668139768255964),(325414936593308252,339563412097365133),(0,7074237752028440),(-3399620991714099,-2719696793371279),(-2152720621883098,-1614540466412324),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f26664 : AnnotatedLeaf := [⟨⟨132047126341571,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨532272297450792,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨521769110486230,[0, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨274597295532517,[0, 9, 2, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨529475381938210,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14688655124501625,[0, 2, 10, 1, 11, 3, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24020572487229720,[0, 9, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨602643527615450,[0, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30755561686831815,[0, 2, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t26664 : CornerProof.Search := (.branch (0,1) (.branch (0,3) (.branch (0,0) .done .done) .done) .done)
def c3293 : Cut := ⟨3293,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-14278408165199213,-13598483966856393),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-8610882487532389,-8341792409797002),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f3293 : AnnotatedLeaf := [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t3293 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (1,0) (.branch (1,3) .done .done) .done)))
def c6467 : Cut := ⟨6467,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(1768559438007110,3537118876014220),(-10878787173485114,-9518938776799475),(-7265432098855454,-6996342021120067),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]⟩
def f6467 : AnnotatedLeaf := [⟨⟨72057594037927936,[12, 0, 6, 2, 7, 1, 3, 4]⟩,(.rotate 1 .terminal)⟩]
def t6467 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,0) .done (.branch (2,1) .done .done)) .done))
def c10092 : Cut := ⟨10092,[(4716158501352293,7074237752028440),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f10092 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t10092 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,1) (.branch (2,3) .done .done) .done) .done))
def c16593 : Cut := ⟨16593,[(56593902016227524,58951981266903670),(311266461089251372,339563412097365133),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-17115087309971327,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f16593 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 10, 3, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t16593 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (0,3) .done (.branch (2,1) .done .done))) .done)
def c19675 : Cut := ⟨19675,[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-7534522176590841,-7265432098855454),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def f19675 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19675 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (0,3) (.branch (0,0) .done .done) .done)))
def c19740 : Cut := ⟨19740,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f19740 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19740 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,0) .done (.branch (1,1) .done .done)) .done))
def c19846 : Cut := ⟨19846,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19846 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t19846 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (2,3) .done (.branch (0,3) .done .done)) .done) .done)
def cuts : List Cut := [c26664,c3293,c6467,c10092,c16593,c19675,c19740,c19846]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26664,t26664,c26664.box),(f3293,t3293,c3293.box),(f6467,t6467,c6467.box),(f10092,t10092,c10092.box),(f16593,t16593,c16593.box),(f19675,t19675,c19675.box),(f19740,t19740,c19740.box),(f19846,t19846,c19846.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26664 : FifthStrict.CornerKernel.rawCheck f26664 t26664 c26664.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26664 : StrictCut c26664 := physical c26664 f26664 t26664 check26664
theorem check3293 : FifthStrict.CornerKernel.rawCheck f3293 t3293 c3293.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3293 : StrictCut c3293 := physical c3293 f3293 t3293 check3293
theorem check6467 : FifthStrict.CornerKernel.rawCheck f6467 t6467 c6467.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6467 : StrictCut c6467 := physical c6467 f6467 t6467 check6467
theorem check10092 : FifthStrict.CornerKernel.rawCheck f10092 t10092 c10092.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10092 : StrictCut c10092 := physical c10092 f10092 t10092 check10092
theorem check16593 : FifthStrict.CornerKernel.rawCheck f16593 t16593 c16593.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16593 : StrictCut c16593 := physical c16593 f16593 t16593 check16593
theorem check19675 : FifthStrict.CornerKernel.rawCheck f19675 t19675 c19675.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19675 : StrictCut c19675 := physical c19675 f19675 t19675 check19675
theorem check19740 : FifthStrict.CornerKernel.rawCheck f19740 t19740 c19740.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19740 : StrictCut c19740 := physical c19740 f19740 t19740 check19740
theorem check19846 : FifthStrict.CornerKernel.rawCheck f19846 t19846 c19846.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19846 : StrictCut c19846 := physical c19846 f19846 t19846 check19846
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26664
  · exact area3293
  · exact area6467
  · exact area10092
  · exact area16593
  · exact area19675
  · exact area19740
  · exact area19846
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0645
