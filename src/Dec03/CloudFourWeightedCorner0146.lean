import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0146
def c6601 : Cut := ⟨6601,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6601 : AnnotatedLeaf := [⟨⟨40860980932472078,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9505545395766847,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6374495504981476,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11138597241914731,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4177974962792801,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩]
def t6601 : CornerProof.Search := (.branch (2,3) .done .done)
def c6703 : Cut := ⟨6703,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f6703 : AnnotatedLeaf := [⟨⟨28403685880242404,[2, 7, 10, 1, 11, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨7295610820749242,[4, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14065318371195420,[2, 7, 10, 1, 11, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9086067723481317,[2, 7, 10, 1, 8, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13206911242259551,[4, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t6703 : CornerProof.Search := (.branch (0,0) .done .done)
def c6704 : Cut := ⟨6704,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f6704 : AnnotatedLeaf := [⟨⟨28403685880242404,[2, 7, 10, 1, 11, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨7295610820749242,[4, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨14065318371195420,[2, 7, 10, 1, 11, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9086067723481317,[2, 7, 10, 1, 8, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13206911242259551,[4, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t6704 : CornerProof.Search := (.branch (0,0) .done .done)
def c6874 : Cut := ⟨6874,[(0,4716158501352293),(123799160660497704,127336279536511924),(0,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,5439393586742556),(0,4305441243766194)]⟩
def f6874 : AnnotatedLeaf := [⟨⟨15762546526098652,[0, 2, 3, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨884591850661342,[0, 2, 5, 3, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨1084977174209386,[0, 8, 5, 3, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨192786922314338,[0, 8, 5, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨54132691564644216,[0, 8, 5, 3, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩]
def t6874 : CornerProof.Search := (.branch (1,3) .done .done)
def c6899 : Cut := ⟨6899,[(61858469574247367,61887292611862537),(85701187335835951,85730010373451121),(5041776197152536,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f6899 : AnnotatedLeaf := [⟨⟨3651723293496659,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1293776735070832,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3314870758731163,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨56843585081751881,[0, 9, 5, 10, 1, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨6953638168877398,[5, 10, 1, 7, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t6899 : CornerProof.Search := (.branch (2,3) .done .done)
def c6919 : Cut := ⟨6919,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f6919 : AnnotatedLeaf := [⟨⟨12573622150083461,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10127245645116784,[0, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨1525101573411231,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33392224890660751,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14439399778655706,[0, 9, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t6919 : CornerProof.Search := (.branch (1,0) .done .done)
def c6920 : Cut := ⟨6920,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6920 : AnnotatedLeaf := [⟨⟨11703618562934258,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22728312348340604,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9830425633340536,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14186609258367486,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13608628234945051,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩]
def t6920 : CornerProof.Search := (.branch (2,1) .done .done)
def c7018 : Cut := ⟨7018,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-18357953355256130),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7018 : AnnotatedLeaf := [⟨⟨15965737267955375,[6, 2, 10, 1, 3, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4044675619582038,[4, 6, 2, 1, 11, 3, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9125357928350099,[4, 6, 2, 10, 1, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14872056761365306,[4, 0, 6, 2, 1, 11, 8]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28049766460675116,[2, 1, 4, 9, 6]⟩,.terminal⟩]
def t7018 : CornerProof.Search := (.branch (0,0) .done .done)
def cuts : List Cut := [c6601,c6703,c6704,c6874,c6899,c6919,c6920,c7018]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6601,t6601,c6601.box),(f6703,t6703,c6703.box),(f6704,t6704,c6704.box),(f6874,t6874,c6874.box),(f6899,t6899,c6899.box),(f6919,t6919,c6919.box),(f6920,t6920,c6920.box),(f7018,t7018,c7018.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6601 : FifthStrict.CornerKernel.rawCheck f6601 t6601 c6601.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6601 : StrictCut c6601 := physical c6601 f6601 t6601 check6601
theorem check6703 : FifthStrict.CornerKernel.rawCheck f6703 t6703 c6703.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6703 : StrictCut c6703 := physical c6703 f6703 t6703 check6703
theorem check6704 : FifthStrict.CornerKernel.rawCheck f6704 t6704 c6704.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6704 : StrictCut c6704 := physical c6704 f6704 t6704 check6704
theorem check6874 : FifthStrict.CornerKernel.rawCheck f6874 t6874 c6874.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6874 : StrictCut c6874 := physical c6874 f6874 t6874 check6874
theorem check6899 : FifthStrict.CornerKernel.rawCheck f6899 t6899 c6899.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6899 : StrictCut c6899 := physical c6899 f6899 t6899 check6899
theorem check6919 : FifthStrict.CornerKernel.rawCheck f6919 t6919 c6919.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6919 : StrictCut c6919 := physical c6919 f6919 t6919 check6919
theorem check6920 : FifthStrict.CornerKernel.rawCheck f6920 t6920 c6920.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6920 : StrictCut c6920 := physical c6920 f6920 t6920 check6920
theorem check7018 : FifthStrict.CornerKernel.rawCheck f7018 t7018 c7018.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7018 : StrictCut c7018 := physical c7018 f7018 t7018 check7018
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6601
  · exact area6703
  · exact area6704
  · exact area6874
  · exact area6899
  · exact area6919
  · exact area6920
  · exact area7018
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0146
