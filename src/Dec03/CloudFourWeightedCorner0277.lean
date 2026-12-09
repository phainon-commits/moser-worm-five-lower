import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0277
def c17593 : Cut := ⟨17593,[(66026219018932111,70742377520284405),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f17593 : AnnotatedLeaf := [⟨⟨25016199109523204,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2820438353867884,[2, 7, 1, 4, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨44220956574536847,[4, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t17593 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done .done) .done)
def c17731 : Cut := ⟨17731,[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(0,14148475504056880),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f17731 : AnnotatedLeaf := [⟨⟨6138214042445092,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨59110944003487363,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨6808435991995480,[6, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩]
def t17731 : CornerProof.Search := (.branch (1,3) (.branch (0,1) .done .done) .done)
def c18038 : Cut := ⟨18038,[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f18038 : AnnotatedLeaf := [⟨⟨41433552417570857,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19762316809587293,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10861724810769785,[0, 9, 2, 5, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩]
def t18038 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) .done .done))
def c18169 : Cut := ⟨18169,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f18169 : AnnotatedLeaf := [⟨⟨25611028927813964,[4, 7, 9, 8, 5, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31712048497541342,[2, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14734516612572628,[0, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t18169 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done .done) .done)
def c18379 : Cut := ⟨18379,[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]⟩
def f18379 : AnnotatedLeaf := [⟨⟨18757904598678108,[4, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22087749570638854,[5, 12, 0, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨31211939868610973,[5, 0, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩]
def t18379 : CornerProof.Search := (.branch (0,3) (.branch (1,1) .done .done) .done)
def c18391 : Cut := ⟨18391,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,1076360310941548),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f18391 : AnnotatedLeaf := [⟨⟨31097004218279934,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13483400423130446,[5, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨27477189396517555,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t18391 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c18401 : Cut := ⟨18401,[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,538180155470774),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f18401 : AnnotatedLeaf := [⟨⟨31097004218279934,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13483400423130446,[5, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨27477189396517555,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t18401 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c18506 : Cut := ⟨18506,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(0,1359848396685639),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-1566146586256450),(2719696793371278,5439393586742556),(-2773839788667467,0)]⟩
def f18506 : AnnotatedLeaf := [⟨⟨14498634493222403,[0, 2, 10, 11, 8, 5]⟩,.terminal⟩,⟨⟨13063684969870658,[0, 2, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨44495274574834873,[2, 7, 10, 11, 4, 0]⟩,(.rotate 4 .terminal)⟩]
def t18506 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def cuts : List Cut := [c17593,c17731,c18038,c18169,c18379,c18391,c18401,c18506]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17593,t17593,c17593.box),(f17731,t17731,c17731.box),(f18038,t18038,c18038.box),(f18169,t18169,c18169.box),(f18379,t18379,c18379.box),(f18391,t18391,c18391.box),(f18401,t18401,c18401.box),(f18506,t18506,c18506.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17593 : FifthStrict.CornerKernel.rawCheck f17593 t17593 c17593.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17593 : StrictCut c17593 := physical c17593 f17593 t17593 check17593
theorem check17731 : FifthStrict.CornerKernel.rawCheck f17731 t17731 c17731.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17731 : StrictCut c17731 := physical c17731 f17731 t17731 check17731
theorem check18038 : FifthStrict.CornerKernel.rawCheck f18038 t18038 c18038.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18038 : StrictCut c18038 := physical c18038 f18038 t18038 check18038
theorem check18169 : FifthStrict.CornerKernel.rawCheck f18169 t18169 c18169.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18169 : StrictCut c18169 := physical c18169 f18169 t18169 check18169
theorem check18379 : FifthStrict.CornerKernel.rawCheck f18379 t18379 c18379.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18379 : StrictCut c18379 := physical c18379 f18379 t18379 check18379
theorem check18391 : FifthStrict.CornerKernel.rawCheck f18391 t18391 c18391.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18391 : StrictCut c18391 := physical c18391 f18391 t18391 check18391
theorem check18401 : FifthStrict.CornerKernel.rawCheck f18401 t18401 c18401.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18401 : StrictCut c18401 := physical c18401 f18401 t18401 check18401
theorem check18506 : FifthStrict.CornerKernel.rawCheck f18506 t18506 c18506.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18506 : StrictCut c18506 := physical c18506 f18506 t18506 check18506
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17593
  · exact area17731
  · exact area18038
  · exact area18169
  · exact area18379
  · exact area18391
  · exact area18401
  · exact area18506
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0277
