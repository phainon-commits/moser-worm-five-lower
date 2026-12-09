import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0316
def c8989 : Cut := ⟨8989,[(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f8989 : AnnotatedLeaf := [⟨⟨10275872060797733,[6, 2, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7810246524951704,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨45539751129796896,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8431724322381601,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t8989 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def c8990 : Cut := ⟨8990,[(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f8990 : AnnotatedLeaf := [⟨⟨12546256897079649,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15091938059613845,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨21758995034494278,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22660404046740162,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t8990 : CornerProof.Search := (.branch (1,3) (.branch (2,1) .done .done) .done)
def c9189 : Cut := ⟨9189,[(0,9432317002704587),(123799160660497704,125567720098504814),(0,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,6458161865649291)]⟩
def f9189 : AnnotatedLeaf := [⟨⟨3588366297239207,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2192239818891904,[0, 2, 8, 3, 10, 1, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨34737464584277960,[0, 2, 8, 5, 10, 1, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨31539523337518863,[0, 2, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t9189 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done .done) .done)
def c9238 : Cut := ⟨9238,[(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9238 : AnnotatedLeaf := [⟨⟨15725455744258757,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8604003221087181,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18664497367090963,[0, 9, 8, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29063637705491033,[0, 9, 7, 8, 10, 11, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def t9238 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done .done) .done)
def c9257 : Cut := ⟨9257,[(56593902016227524,75458536021636699),(309497901651244261,311266461089251372),(0,14148475504056880),(10878787173485113,19037877553598947),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def f9257 : AnnotatedLeaf := [⟨⟨16125415599306730,[0, 9, 6, 7, 8, 11, 5]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31264362448003852,[0, 6, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2796250420989202,[0, 9, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21871565569628150,[0, 9, 6, 7, 10, 1, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t9257 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done .done))
def c9298 : Cut := ⟨9298,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,28296951008113761),(-21757574346970227,-16318180760227671),(-9687242798473938,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]⟩
def f9298 : AnnotatedLeaf := [⟨⟨12344199536775350,[4, 0, 6, 2, 1, 8]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7285423246056753,[4, 6, 2, 7, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨23009864836012580,[2, 7, 1, 4, 0, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨29418106419083251,[0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t9298 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) .done .done))
def c9552 : Cut := ⟨9552,[(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f9552 : AnnotatedLeaf := [⟨⟨13031349917179673,[4, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨24904756491908808,[4, 0, 8, 1, 6]⟩,.terminal⟩,⟨⟨10839431045003853,[0, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23282056583835600,[0, 2, 1, 4, 7]⟩,.terminal⟩]
def t9552 : CornerProof.Search := (.branch (1,3) (.branch (0,0) .done .done) .done)
def c9564 : Cut := ⟨9564,[(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f9564 : AnnotatedLeaf := [⟨⟨13031349917179673,[4, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨24904756491908808,[4, 0, 8, 1, 6]⟩,.terminal⟩,⟨⟨10839431045003853,[0, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23282056583835600,[0, 2, 1, 4, 7]⟩,.terminal⟩]
def t9564 : CornerProof.Search := (.branch (1,3) (.branch (0,0) .done .done) .done)
def cuts : List Cut := [c8989,c8990,c9189,c9238,c9257,c9298,c9552,c9564]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8989,t8989,c8989.box),(f8990,t8990,c8990.box),(f9189,t9189,c9189.box),(f9238,t9238,c9238.box),(f9257,t9257,c9257.box),(f9298,t9298,c9298.box),(f9552,t9552,c9552.box),(f9564,t9564,c9564.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8989 : FifthStrict.CornerKernel.rawCheck f8989 t8989 c8989.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8989 : StrictCut c8989 := physical c8989 f8989 t8989 check8989
theorem check8990 : FifthStrict.CornerKernel.rawCheck f8990 t8990 c8990.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8990 : StrictCut c8990 := physical c8990 f8990 t8990 check8990
theorem check9189 : FifthStrict.CornerKernel.rawCheck f9189 t9189 c9189.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9189 : StrictCut c9189 := physical c9189 f9189 t9189 check9189
theorem check9238 : FifthStrict.CornerKernel.rawCheck f9238 t9238 c9238.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9238 : StrictCut c9238 := physical c9238 f9238 t9238 check9238
theorem check9257 : FifthStrict.CornerKernel.rawCheck f9257 t9257 c9257.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9257 : StrictCut c9257 := physical c9257 f9257 t9257 check9257
theorem check9298 : FifthStrict.CornerKernel.rawCheck f9298 t9298 c9298.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9298 : StrictCut c9298 := physical c9298 f9298 t9298 check9298
theorem check9552 : FifthStrict.CornerKernel.rawCheck f9552 t9552 c9552.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9552 : StrictCut c9552 := physical c9552 f9552 t9552 check9552
theorem check9564 : FifthStrict.CornerKernel.rawCheck f9564 t9564 c9564.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9564 : StrictCut c9564 := physical c9564 f9564 t9564 check9564
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8989
  · exact area8990
  · exact area9189
  · exact area9238
  · exact area9257
  · exact area9298
  · exact area9552
  · exact area9564
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0316
