import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0835
def c11156 : Cut := ⟨11156,[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,14148475504056880),(-10878787173485114,-9518938776799475),(8610882487532388,10763603109415485),(-12918559768513574,-12238635570170754),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f11156 : AnnotatedLeaf := [⟨⟨8065352889815309,[7, 0, 8, 5, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5478673694462105,[7, 0, 8, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨8073821314439429,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨50439746139211091,[7, 0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t11156 : CornerProof.Search := (.branch (2,0) (.branch (0,0) (.branch (1,0) .done (.branch (0,3) (.branch (0,1) .done .done) .done)) .done) .done)
def c11320 : Cut := ⟨11320,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(0,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f11320 : AnnotatedLeaf := [⟨⟨6965203124490109,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16302453325637763,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25844085020383617,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨22945852567416445,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11320 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done (.branch (0,0) (.branch (2,3) (.branch (2,0) .done .done) .done) .done)))
def c11385 : Cut := ⟨11385,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1458148105464284),(0,5439393586742556),(-4305441243766195,0)]⟩
def f11385 : AnnotatedLeaf := [⟨⟨13782243297616876,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3467346068867299,[0, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨44871901244184643,[0, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9936103427259116,[0, 9, 2, 7, 1, 3, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t11385 : CornerProof.Search := (.branch (1,1) (.branch (1,0) (.branch (0,0) .done (.branch (2,1) .done (.branch (1,3) .done .done))) .done) .done)
def c11448 : Cut := ⟨11448,[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-15069044353181680,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11448 : AnnotatedLeaf := [⟨⟨40379280960360112,[0, 9, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨484900121920784,[0, 9, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20930156522240684,[2, 7, 10, 1, 11, 12, 0, 6]⟩,(.cut 4 7 true (.side 12 true) .terminal (.cut 0 2 true (.side 2 true) .terminal .terminal))⟩,⟨⟨10263256433406355,[0, 9, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t11448 : CornerProof.Search := (.branch (1,0) (.branch (0,1) .done (.branch (0,0) .done (.branch (1,1) .done (.branch (1,3) .done .done)))) .done)
def c11692 : Cut := ⟨11692,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(10878787173485113,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f11692 : AnnotatedLeaf := [⟨⟨31153270822930014,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3890981022897186,[0, 9, 2, 7, 1, 8, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨23168986401344669,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨13844355790756065,[0, 9, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t11692 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (2,1) .done (.branch (0,1) (.branch (1,1) .done .done) .done)) .done))
def c11788 : Cut := ⟨11788,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,14148475504056880),(-14278408165199213,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,6458161865649291)]⟩
def f11788 : AnnotatedLeaf := [⟨⟨4413558619588522,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨39974886464802263,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15643662736920741,[7, 0, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨12025486216616408,[7, 0, 2, 5, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t11788 : CornerProof.Search := (.branch (2,0) (.branch (0,3) (.branch (1,3) .done (.branch (0,1) .done (.branch (1,0) .done .done))) .done) .done)
def c11821 : Cut := ⟨11821,[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,14148475504056880),(-14958332363542032,-13598483966856393),(7534522176590839,8072702332061613),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,6458161865649291)]⟩
def f11821 : AnnotatedLeaf := [⟨⟨34754853234658205,[4, 7, 0, 2, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26432118104606462,[7, 0, 2, 8, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1446198796091173,[0, 2, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9424423902572094,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t11821 : CornerProof.Search := (.branch (2,0) (.branch (1,3) (.branch (2,3) .done (.branch (0,0) .done (.branch (2,1) .done .done))) .done) .done)
def c11887 : Cut := ⟨11887,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f11887 : AnnotatedLeaf := [⟨⟨25246142169915230,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16587654904939279,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14728780900144803,[0, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15495016062928622,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t11887 : CornerProof.Search := (.branch (1,0) (.branch (2,3) .done (.branch (0,0) .done (.branch (0,3) .done (.branch (2,0) .done .done)))) .done)
def cuts : List Cut := [c11156,c11320,c11385,c11448,c11692,c11788,c11821,c11887]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11156,t11156,c11156.box),(f11320,t11320,c11320.box),(f11385,t11385,c11385.box),(f11448,t11448,c11448.box),(f11692,t11692,c11692.box),(f11788,t11788,c11788.box),(f11821,t11821,c11821.box),(f11887,t11887,c11887.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11156 : FifthStrict.CornerKernel.rawCheck f11156 t11156 c11156.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11156 : StrictCut c11156 := physical c11156 f11156 t11156 check11156
theorem check11320 : FifthStrict.CornerKernel.rawCheck f11320 t11320 c11320.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11320 : StrictCut c11320 := physical c11320 f11320 t11320 check11320
theorem check11385 : FifthStrict.CornerKernel.rawCheck f11385 t11385 c11385.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11385 : StrictCut c11385 := physical c11385 f11385 t11385 check11385
theorem check11448 : FifthStrict.CornerKernel.rawCheck f11448 t11448 c11448.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11448 : StrictCut c11448 := physical c11448 f11448 t11448 check11448
theorem check11692 : FifthStrict.CornerKernel.rawCheck f11692 t11692 c11692.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11692 : StrictCut c11692 := physical c11692 f11692 t11692 check11692
theorem check11788 : FifthStrict.CornerKernel.rawCheck f11788 t11788 c11788.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11788 : StrictCut c11788 := physical c11788 f11788 t11788 check11788
theorem check11821 : FifthStrict.CornerKernel.rawCheck f11821 t11821 c11821.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11821 : StrictCut c11821 := physical c11821 f11821 t11821 check11821
theorem check11887 : FifthStrict.CornerKernel.rawCheck f11887 t11887 c11887.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11887 : StrictCut c11887 := physical c11887 f11887 t11887 check11887
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11156
  · exact area11320
  · exact area11385
  · exact area11448
  · exact area11692
  · exact area11788
  · exact area11821
  · exact area11887
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0835
