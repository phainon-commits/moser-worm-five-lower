import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0562
def c2685 : Cut := ⟨2685,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]⟩
def f2685 : AnnotatedLeaf := [⟨⟨14307341310525129,[5, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32959098227820083,[4, 9, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨77046861772067,[4, 0, 9, 6, 2, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7474449482349226,[9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17239658155461428,[4, 0, 9, 6, 2, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t2685 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) .done (.branch (1,1) .done .done)))
def c2703 : Cut := ⟨2703,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,14148475504056880),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f2703 : AnnotatedLeaf := [⟨⟨2095646976371085,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨614852895521349,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13148417448939099,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨37252719755727992,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨18945956961368409,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t2703 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)
def c2760 : Cut := ⟨2760,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-10225422953944712),(-5439393586742557,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f2760 : AnnotatedLeaf := [⟨⟨10051543079614796,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27835762972429844,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8424196033186894,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5166040293513509,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨20580051659182890,[4, 0, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩]
def t2760 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c2836 : Cut := ⟨2836,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-4305441243766195),(-7479166181771017,-6799241983428197),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f2836 : AnnotatedLeaf := [⟨⟨40404625521333665,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨24688560410503589,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨320166085336373,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2295673734844229,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4348568285910078,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t2836 : CornerProof.Search := (.branch (1,3) (.branch (0,0) (.branch (0,3) .done .done) .done) .done)
def c2882 : Cut := ⟨2882,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,10611356628042660),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]⟩
def f2882 : AnnotatedLeaf := [⟨⟨8074071786636304,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16755841869052227,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1022579188882618,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16120487652508070,[0, 9, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30084613540848714,[0, 9, 6, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t2882 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (2,3) .done .done)) .done)
def c2896 : Cut := ⟨2896,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f2896 : AnnotatedLeaf := [⟨⟨7279215779846185,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨23686562048088268,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨3381838276383846,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18579929710036922,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19130048223572712,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 1 5 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t2896 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) (.branch (1,0) .done .done) .done))
def c2935 : Cut := ⟨2935,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f2935 : AnnotatedLeaf := [⟨⟨7404036458850439,[0, 6, 2, 10, 1, 11, 3, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨773085389245542,[0, 6, 2, 1, 11, 5]⟩,(.rotate 2 .terminal)⟩,⟨⟨15347350437731979,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8343957515981101,[0, 6, 2, 1, 11, 8, 5]⟩,(.rotate 2 .terminal)⟩,⟨⟨40189164236118873,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2935 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def c3078 : Cut := ⟨3078,[(71067360526655314,71355590902807024),(344869090411386463,344892783981067922),(3597886077638097,3886116453789807),(-13935491528299065,-13647261152147355),(-7623028441388459,-7534522176590841),(-14958332363542032,-14361341137461124),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f3078 : AnnotatedLeaf := [⟨⟨21456345789660389,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨22233000192311715,[4, 0, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18098651418965267,[12, 0, 9, 6, 2, 1, 11]⟩,(.rotate 4 .terminal)⟩,⟨⟨5460513667555073,[6, 2, 1, 11, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨4809082969435490,[4, 0, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t3078 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,1) .done .done) .done))
def cuts : List Cut := [c2685,c2703,c2760,c2836,c2882,c2896,c2935,c3078]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2685,t2685,c2685.box),(f2703,t2703,c2703.box),(f2760,t2760,c2760.box),(f2836,t2836,c2836.box),(f2882,t2882,c2882.box),(f2896,t2896,c2896.box),(f2935,t2935,c2935.box),(f3078,t3078,c3078.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2685 : FifthStrict.CornerKernel.rawCheck f2685 t2685 c2685.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2685 : StrictCut c2685 := physical c2685 f2685 t2685 check2685
theorem check2703 : FifthStrict.CornerKernel.rawCheck f2703 t2703 c2703.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2703 : StrictCut c2703 := physical c2703 f2703 t2703 check2703
theorem check2760 : FifthStrict.CornerKernel.rawCheck f2760 t2760 c2760.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2760 : StrictCut c2760 := physical c2760 f2760 t2760 check2760
theorem check2836 : FifthStrict.CornerKernel.rawCheck f2836 t2836 c2836.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2836 : StrictCut c2836 := physical c2836 f2836 t2836 check2836
theorem check2882 : FifthStrict.CornerKernel.rawCheck f2882 t2882 c2882.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2882 : StrictCut c2882 := physical c2882 f2882 t2882 check2882
theorem check2896 : FifthStrict.CornerKernel.rawCheck f2896 t2896 c2896.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2896 : StrictCut c2896 := physical c2896 f2896 t2896 check2896
theorem check2935 : FifthStrict.CornerKernel.rawCheck f2935 t2935 c2935.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2935 : StrictCut c2935 := physical c2935 f2935 t2935 check2935
theorem check3078 : FifthStrict.CornerKernel.rawCheck f3078 t3078 c3078.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3078 : StrictCut c3078 := physical c3078 f3078 t3078 check3078
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2685
  · exact area2703
  · exact area2760
  · exact area2836
  · exact area2882
  · exact area2896
  · exact area2935
  · exact area3078
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0562
