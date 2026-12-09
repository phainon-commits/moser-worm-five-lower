import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0118
def c26140 : Cut := ⟨26140,[(61310060517579817,63668139768255964),(28296951008113761,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-11839963420357035),(-19037877553598949,-10878787173485114),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f26140 : AnnotatedLeaf := [⟨⟨4190604276936442,[0, 8, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39176886113661819,[5, 6, 10, 1, 11, 7, 4, 0, 9]⟩,(.cut 0 5 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20159922647230996,[2, 10, 1, 7, 12, 4, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8530181000098677,[0, 8, 5, 6, 10, 1, 11, 12]⟩,(.cut 4 6 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t26140 : CornerProof.Search := (.branch (1,3) .done .done)
def c26142 : Cut := ⟨26142,[(61310060517579817,63668139768255964),(28296951008113761,42445426512170641),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-15864903185508025,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f26142 : AnnotatedLeaf := [⟨⟨25425546581290391,[5, 6, 1, 11, 7, 4, 0, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20788140680897670,[0, 9, 5, 6, 10, 1, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4493419334978236,[0, 9, 5, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21350487440761637,[2, 1, 11, 7, 4, 0, 9]⟩,.terminal⟩]
def t26142 : CornerProof.Search := (.branch (1,0) .done .done)
def c26146 : Cut := ⟨26146,[(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-16318180760227671),(-16115565614432123,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f26146 : AnnotatedLeaf := [⟨⟨633665618885471,[4, 9, 2, 10, 1, 7, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23357359291621026,[4, 9, 5, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31084532850191819,[4, 5, 10, 1, 11, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16982036277229618,[4, 9, 5, 6, 10, 1, 7, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩]
def t26146 : CornerProof.Search := (.branch (1,0) .done .done)
def c26203 : Cut := ⟨26203,[(61310060517579817,66026219018932111),(7074237752028440,28296951008113761),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-12852264530198865,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]⟩
def f26203 : AnnotatedLeaf := [⟨⟨7924849444525416,[4, 0, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5938688582166703,[2, 6, 1, 11, 7, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨51198452868685015,[4, 5, 6, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6995603142550800,[4, 0, 2, 10, 1, 11, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t26203 : CornerProof.Search := (.branch (1,3) .done .done)
def c26262 : Cut := ⟨26262,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(0,10878787173485113),(0,4305441243766194)]⟩
def f26262 : AnnotatedLeaf := [⟨⟨2879144615358451,[0, 9, 2, 1, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15155673304926442,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨24303548952330894,[0, 9, 5, 1, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29719227165312148,[0, 5, 11, 7]⟩,.terminal⟩]
def t26262 : CornerProof.Search := (.branch (1,0) .done .done)
def c26271 : Cut := ⟨26271,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(0,10878787173485113),(-8610882487532389,0)]⟩
def f26271 : AnnotatedLeaf := [⟨⟨27185720680032185,[0, 5, 1, 7, 10]⟩,.terminal⟩,⟨⟨5088773728060173,[0, 5, 6, 1, 7]⟩,.terminal⟩,⟨⟨22559870084171979,[0, 5, 12, 1, 7]⟩,.terminal⟩,⟨⟨17223229545663597,[0, 11, 5, 1, 7]⟩,.terminal⟩]
def t26271 : CornerProof.Search := (.branch (1,0) .done .done)
def c26332 : Cut := ⟨26332,[(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f26332 : AnnotatedLeaf := [⟨⟨18240958177603553,[4, 7, 0, 8, 1, 11, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3004504433806188,[2, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7595363213483229,[4, 7, 9, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨43216768213034964,[4, 7, 12, 0, 8, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t26332 : CornerProof.Search := (.branch (1,3) .done .done)
def c26353 : Cut := ⟨26353,[(16506554754733027,17685594380071100),(127336279536511924,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,3887118807914348),(-5439393586742557,0),(0,4305441243766194)]⟩
def f26353 : AnnotatedLeaf := [⟨⟨30857592429743354,[0, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7409689960967503,[4, 0, 2, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨15756925889648506,[0, 2, 5, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18033385757568572,[0, 2, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩]
def t26353 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c26140,c26142,c26146,c26203,c26262,c26271,c26332,c26353]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26140,t26140,c26140.box),(f26142,t26142,c26142.box),(f26146,t26146,c26146.box),(f26203,t26203,c26203.box),(f26262,t26262,c26262.box),(f26271,t26271,c26271.box),(f26332,t26332,c26332.box),(f26353,t26353,c26353.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26140 : FifthStrict.CornerKernel.rawCheck f26140 t26140 c26140.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26140 : StrictCut c26140 := physical c26140 f26140 t26140 check26140
theorem check26142 : FifthStrict.CornerKernel.rawCheck f26142 t26142 c26142.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26142 : StrictCut c26142 := physical c26142 f26142 t26142 check26142
theorem check26146 : FifthStrict.CornerKernel.rawCheck f26146 t26146 c26146.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26146 : StrictCut c26146 := physical c26146 f26146 t26146 check26146
theorem check26203 : FifthStrict.CornerKernel.rawCheck f26203 t26203 c26203.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26203 : StrictCut c26203 := physical c26203 f26203 t26203 check26203
theorem check26262 : FifthStrict.CornerKernel.rawCheck f26262 t26262 c26262.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26262 : StrictCut c26262 := physical c26262 f26262 t26262 check26262
theorem check26271 : FifthStrict.CornerKernel.rawCheck f26271 t26271 c26271.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26271 : StrictCut c26271 := physical c26271 f26271 t26271 check26271
theorem check26332 : FifthStrict.CornerKernel.rawCheck f26332 t26332 c26332.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26332 : StrictCut c26332 := physical c26332 f26332 t26332 check26332
theorem check26353 : FifthStrict.CornerKernel.rawCheck f26353 t26353 c26353.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26353 : StrictCut c26353 := physical c26353 f26353 t26353 check26353
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26140
  · exact area26142
  · exact area26146
  · exact area26203
  · exact area26262
  · exact area26271
  · exact area26332
  · exact area26353
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0118
