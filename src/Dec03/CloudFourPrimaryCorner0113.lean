import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0113
def c2164 : Cut := ⟨2164,[(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-3059658892542689,-2719696793371279),(-8610882487532389,-8072702332061615),(0,169981049585704),(-3229080932824647,-2152720621883098)]⟩
def f2164 : AnnotatedLeaf := [⟨⟨22797922401454336,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19349096633465856,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15051893473910016,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14858681529097728,[12, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩]
def t2164 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (2,3) .done .done)) .done)
def c2286 : Cut := ⟨2286,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-12070686792434897,-8610882487532389),(0,10878787173485113),(-8610882487532389,-2796167554756059),(0,5439393586742556),(-6458161865649292,-4305441243766195)]⟩
def f2286 : AnnotatedLeaf := [⟨⟨4322371576172544,[9, 2, 3, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨21266666945796864,[10, 11, 1, 4, 0, 9, 2]⟩,(.cut 3 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36170815031052544,[10, 1, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10297740484905984,[10, 1, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩]
def t2286 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) .done .done)))
def c2293 : Cut := ⟨2293,[(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-14068927461915723,-8610882487532389),(0,5439393586742556),(-16469921082904620,-8610882487532389),(0,5439393586742556),(-4843621399236970,-4305441243766195)]⟩
def f2293 : AnnotatedLeaf := [⟨⟨4322371576172544,[9, 2, 3, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨21266666945796864,[10, 11, 1, 4, 0, 9, 2]⟩,(.cut 3 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36170815031052544,[10, 1, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10297740484905984,[10, 1, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩]
def t2293 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done (.branch (0,3) .done .done)) .done)
def c2294 : Cut := ⟨2294,[(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-14068927461915723,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4843621399236970,-4305441243766195)]⟩
def f2294 : AnnotatedLeaf := [⟨⟨4322371576172544,[9, 2, 3, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨21266666945796864,[10, 11, 1, 4, 0, 9, 2]⟩,(.cut 3 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36170815031052544,[10, 1, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10297740484905984,[10, 1, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩]
def t2294 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done (.branch (0,3) .done .done)) .done)
def c2370 : Cut := ⟨2370,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,538180155470774)]⟩
def f2370 : AnnotatedLeaf := [⟨⟨51357803722006016,[1, 11, 4, 12, 0, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨148878129752320,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨19022204142754560,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1528708043415040,[0, 2, 3, 11, 4]⟩,.terminal⟩]
def t2370 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)
def c2542 : Cut := ⟨2542,[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(12238635570170752,13598483966856391),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]⟩
def f2542 : AnnotatedLeaf := [⟨⟨45446875301056000,[6, 4, 7, 0, 8, 5, 3, 1]⟩,.terminal⟩,⟨⟨12432892519203584,[2, 3, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨8228364596473600,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨5949461621194752,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩]
def t2542 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (0,1) .done .done) .done) .done)
def c3303 : Cut := ⟨3303,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f3303 : AnnotatedLeaf := [⟨⟨37674880031820800,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨13843078734859520,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨10351465869239808,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10188169402007808,[6, 2, 1, 8, 5, 4, 0]⟩,.terminal⟩]
def t3303 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (0,3) .done .done)) .done)
def c3304 : Cut := ⟨3304,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f3304 : AnnotatedLeaf := [⟨⟨37674880031820800,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨13843078734859520,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨10351465869239808,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10188169402007808,[6, 2, 1, 8, 5, 4, 0]⟩,.terminal⟩]
def t3304 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (0,3) .done .done)) .done)
def cuts : List Cut := [c2164,c2286,c2293,c2294,c2370,c2542,c3303,c3304]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2164,t2164,c2164.box),(f2286,t2286,c2286.box),(f2293,t2293,c2293.box),(f2294,t2294,c2294.box),(f2370,t2370,c2370.box),(f2542,t2542,c2542.box),(f3303,t3303,c3303.box),(f3304,t3304,c3304.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2164 : FifthStrict.CornerKernel.rawCheck f2164 t2164 c2164.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2164 : StrictCut c2164 := physical c2164 f2164 t2164 check2164
theorem check2286 : FifthStrict.CornerKernel.rawCheck f2286 t2286 c2286.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2286 : StrictCut c2286 := physical c2286 f2286 t2286 check2286
theorem check2293 : FifthStrict.CornerKernel.rawCheck f2293 t2293 c2293.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2293 : StrictCut c2293 := physical c2293 f2293 t2293 check2293
theorem check2294 : FifthStrict.CornerKernel.rawCheck f2294 t2294 c2294.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2294 : StrictCut c2294 := physical c2294 f2294 t2294 check2294
theorem check2370 : FifthStrict.CornerKernel.rawCheck f2370 t2370 c2370.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2370 : StrictCut c2370 := physical c2370 f2370 t2370 check2370
theorem check2542 : FifthStrict.CornerKernel.rawCheck f2542 t2542 c2542.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2542 : StrictCut c2542 := physical c2542 f2542 t2542 check2542
theorem check3303 : FifthStrict.CornerKernel.rawCheck f3303 t3303 c3303.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3303 : StrictCut c3303 := physical c3303 f3303 t3303 check3303
theorem check3304 : FifthStrict.CornerKernel.rawCheck f3304 t3304 c3304.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3304 : StrictCut c3304 := physical c3304 f3304 t3304 check3304
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2164
  · exact area2286
  · exact area2293
  · exact area2294
  · exact area2370
  · exact area2542
  · exact area3303
  · exact area3304
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0113
