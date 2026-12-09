import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0253
def c33768 : Cut := ⟨33768,[(70742377520284405,75458536021636699),(346637649849393573,360786125353450453),(14148475504056880,17685594380071100),(-16318180760227671,-14958332363542032),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-1756190564196141)]⟩
def f33768 : AnnotatedLeaf := [⟨⟨52783184621653321,[0, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19274409416274614,[0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t33768 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def c33910 : Cut := ⟨33910,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195)]⟩
def f33910 : AnnotatedLeaf := [⟨⟨40245326397446762,[0, 9, 6, 2, 7, 10, 11, 1, 4]⟩,(.rotate 8 .terminal)⟩,⟨⟨31812267640481173,[0, 9, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t33910 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c33981 : Cut := ⟨33981,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-11937401140167001,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]⟩
def f33981 : AnnotatedLeaf := [⟨⟨57584182224634599,[0, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14473411813293336,[0, 2, 7, 3, 11, 8, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩]
def t33981 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done .done))
def c34079 : Cut := ⟨34079,[(58657221360569151,58951981266903670),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-6727251943384680,-6458161865649292),(1699810495857048,2039772595028458),(-9466322862064935,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f34079 : AnnotatedLeaf := [⟨⟨45024784832648598,[0, 9, 8, 2, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27032809205279337,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t34079 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done .done) .done)
def c34127 : Cut := ⟨34127,[(66026219018932111,66615738831601147),(33602629322135091,35371188760142201),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-13185413809033971,-12916323731298583),(-18357953355256130,-17678029156913310),(-16145404664123229,-15069044353181680),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f34127 : AnnotatedLeaf := [⟨⟨55028802398173273,[4, 5, 2, 6, 10, 1, 11, 12]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17028791639754662,[5, 2, 1, 11, 12, 0, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t34127 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done .done) .done)
def c34162 : Cut := ⟨34162,[(0,589519812669036),(120262041784483484,123799160660497704),(6189958033024885,7074237752028440),(-6799241983428197,-5439393586742557),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-2719696793371279,-2039772595028460),(2152720621883097,3229080932824645)]⟩
def f34162 : AnnotatedLeaf := [⟨⟨31411686504857404,[0, 8, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨40645907533070531,[0, 9, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) .terminal)⟩]
def t34162 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) .done .done))
def c34174 : Cut := ⟨34174,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8610882487532388,9335371155267928),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f34174 : AnnotatedLeaf := [⟨⟨41673820425063837,[7, 0, 8, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨30383773612864098,[7, 0, 8, 5, 10, 1, 11, 4]⟩,.terminal⟩]
def t34174 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c34234 : Cut := ⟨34234,[(11790396253380733,12379916066049769),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(8610882487532388,10219192854364192),(-8159090380113836,-5439393586742557),(7343876517740932,8610882487532388),(-6119317785085377,-5439393586742557),(0,2152720621883097)]⟩
def f34234 : AnnotatedLeaf := [⟨⟨56252881569526109,[9, 8, 5, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15804712468401826,[9, 8, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t34234 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) .done .done))
def cuts : List Cut := [c33768,c33910,c33981,c34079,c34127,c34162,c34174,c34234]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33768,t33768,c33768.box),(f33910,t33910,c33910.box),(f33981,t33981,c33981.box),(f34079,t34079,c34079.box),(f34127,t34127,c34127.box),(f34162,t34162,c34162.box),(f34174,t34174,c34174.box),(f34234,t34234,c34234.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33768 : FifthStrict.CornerKernel.rawCheck f33768 t33768 c33768.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33768 : StrictCut c33768 := physical c33768 f33768 t33768 check33768
theorem check33910 : FifthStrict.CornerKernel.rawCheck f33910 t33910 c33910.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33910 : StrictCut c33910 := physical c33910 f33910 t33910 check33910
theorem check33981 : FifthStrict.CornerKernel.rawCheck f33981 t33981 c33981.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33981 : StrictCut c33981 := physical c33981 f33981 t33981 check33981
theorem check34079 : FifthStrict.CornerKernel.rawCheck f34079 t34079 c34079.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34079 : StrictCut c34079 := physical c34079 f34079 t34079 check34079
theorem check34127 : FifthStrict.CornerKernel.rawCheck f34127 t34127 c34127.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34127 : StrictCut c34127 := physical c34127 f34127 t34127 check34127
theorem check34162 : FifthStrict.CornerKernel.rawCheck f34162 t34162 c34162.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34162 : StrictCut c34162 := physical c34162 f34162 t34162 check34162
theorem check34174 : FifthStrict.CornerKernel.rawCheck f34174 t34174 c34174.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34174 : StrictCut c34174 := physical c34174 f34174 t34174 check34174
theorem check34234 : FifthStrict.CornerKernel.rawCheck f34234 t34234 c34234.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34234 : StrictCut c34234 := physical c34234 f34234 t34234 check34234
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33768
  · exact area33910
  · exact area33981
  · exact area34079
  · exact area34127
  · exact area34162
  · exact area34174
  · exact area34234
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0253
