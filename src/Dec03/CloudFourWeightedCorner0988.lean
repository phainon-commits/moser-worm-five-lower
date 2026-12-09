import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0988
def c5149 : Cut := ⟨5149,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f5149 : AnnotatedLeaf := [⟨⟨10143835228548273,[0, 9, 6, 2, 7, 10, 3, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 3 true) .terminal .terminal))⟩,⟨⟨7989643480979490,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19429376386525611,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨34494738941874560,[0, 9, 6, 2, 7, 10, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t5149 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) (.branch (1,3) (.branch (0,0) (.branch (0,3) .done (.branch (2,0) .done .done)) .done) .done) .done)))
def c5155 : Cut := ⟨5155,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f5155 : AnnotatedLeaf := [⟨⟨10143835228548273,[0, 9, 6, 2, 7, 10, 3, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 3 true) .terminal .terminal))⟩,⟨⟨7989643480979490,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19429376386525611,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨34494738941874560,[0, 9, 6, 2, 7, 10, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t5155 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) (.branch (1,3) (.branch (0,3) .done (.branch (0,0) (.branch (2,0) .done .done) .done)) .done) .done)))
def c5347 : Cut := ⟨5347,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-7534522176590841,-6996342021120067),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5347 : AnnotatedLeaf := [⟨⟨18316358577170135,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨11588878722342,[9, 6, 2, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨49179020588079366,[2, 7, 1, 8, 5, 12, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨4550625993956090,[0, 6, 2, 10, 1, 5, 12]⟩,.terminal⟩]
def t5347 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (2,1) (.branch (1,1) (.branch (1,3) (.branch (0,3) (.branch (0,1) .done .done) .done) .done) .done) .done) .done))
def c5773 : Cut := ⟨5773,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-8851277429882021),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f5773 : AnnotatedLeaf := [⟨⟨9655498690111656,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨8774233954739827,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30840080416779504,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22787780976296947,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t5773 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (2,3) .done (.branch (0,3) .done (.branch (1,1) .done (.branch (1,3) .done (.branch (1,0) .done .done))))) .done))
def c6192 : Cut := ⟨6192,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6192 : AnnotatedLeaf := [⟨⟨9531289772676748,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7532344812271795,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26117153253770650,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨28876806199208741,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t6192 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (2,0) (.branch (2,1) (.branch (1,1) (.branch (1,3) .done .done) .done) .done) .done) .done)))
def c6255 : Cut := ⟨6255,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6255 : AnnotatedLeaf := [⟨⟨26368850141514756,[4, 9, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7416629827849296,[5, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨24041242208079500,[5, 9, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14230871860484382,[5, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6255 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) (.branch (2,0) .done (.branch (1,1) .done (.branch (1,3) .done (.branch (2,1) (.branch (0,1) .done .done) .done)))))
def c6586 : Cut := ⟨6586,[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(8610882487532388,11895781394426635),(-5439393586742557,0),(4537894718676907,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6586 : AnnotatedLeaf := [⟨⟨13652815838759369,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21149794719316734,[4, 7, 0, 9, 8, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11554012381573942,[4, 0, 9, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25700971098277889,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t6586 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (1,1) (.branch (0,0) .done (.branch (1,3) .done (.branch (2,3) (.branch (0,1) .done .done) .done))) .done) .done))
def c6903 : Cut := ⟨6903,[(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f6903 : AnnotatedLeaf := [⟨⟨22558751511580977,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22617915984373722,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨544470638770626,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26336455903202609,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t6903 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done (.branch (1,1) (.branch (2,3) .done (.branch (0,1) .done .done)) .done)) .done)) .done)
def cuts : List Cut := [c5149,c5155,c5347,c5773,c6192,c6255,c6586,c6903]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5149,t5149,c5149.box),(f5155,t5155,c5155.box),(f5347,t5347,c5347.box),(f5773,t5773,c5773.box),(f6192,t6192,c6192.box),(f6255,t6255,c6255.box),(f6586,t6586,c6586.box),(f6903,t6903,c6903.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5149 : FifthStrict.CornerKernel.rawCheck f5149 t5149 c5149.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5149 : StrictCut c5149 := physical c5149 f5149 t5149 check5149
theorem check5155 : FifthStrict.CornerKernel.rawCheck f5155 t5155 c5155.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5155 : StrictCut c5155 := physical c5155 f5155 t5155 check5155
theorem check5347 : FifthStrict.CornerKernel.rawCheck f5347 t5347 c5347.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5347 : StrictCut c5347 := physical c5347 f5347 t5347 check5347
theorem check5773 : FifthStrict.CornerKernel.rawCheck f5773 t5773 c5773.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5773 : StrictCut c5773 := physical c5773 f5773 t5773 check5773
theorem check6192 : FifthStrict.CornerKernel.rawCheck f6192 t6192 c6192.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6192 : StrictCut c6192 := physical c6192 f6192 t6192 check6192
theorem check6255 : FifthStrict.CornerKernel.rawCheck f6255 t6255 c6255.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6255 : StrictCut c6255 := physical c6255 f6255 t6255 check6255
theorem check6586 : FifthStrict.CornerKernel.rawCheck f6586 t6586 c6586.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6586 : StrictCut c6586 := physical c6586 f6586 t6586 check6586
theorem check6903 : FifthStrict.CornerKernel.rawCheck f6903 t6903 c6903.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6903 : StrictCut c6903 := physical c6903 f6903 t6903 check6903
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5149
  · exact area5155
  · exact area5347
  · exact area5773
  · exact area6192
  · exact area6255
  · exact area6586
  · exact area6903
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0988
