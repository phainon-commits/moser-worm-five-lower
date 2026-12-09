import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0228
def c34238 : Cut := ⟨34238,[(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-5099431487571148),(1076360310941548,2152720621883097)]⟩
def f34238 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 0, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t34238 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done .done))
def c34759 : Cut := ⟨34759,[(66026219018932111,66615738831601147),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f34759 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t34759 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) .done .done))
def c34822 : Cut := ⟨34822,[(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8821823167743078),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f34822 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩]
def t34822 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c35040 : Cut := ⟨35040,[(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(-4079545190056918,-2719696793371279),(-7803612254326228,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f35040 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t35040 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c2475 : Cut := ⟨2475,[(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]⟩
def f2475 : AnnotatedLeaf := [⟨⟨10571389837607282,[7, 0, 9, 2, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨61486204200320653,[4, 7, 0, 9, 8, 3, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩]
def t2475 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done .done) .done)
def c2552 : Cut := ⟨2552,[(0,4716158501352293),(113187804032455044,141484755040568805),(7074237752028440,14148475504056880),(19037877553598947,20397725950284586),(8610882487532388,11433537693280850),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388)]⟩
def f2552 : AnnotatedLeaf := [⟨⟨60951413850246205,[0, 2, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11106180187681730,[0, 1, 3, 11, 4]⟩,.terminal⟩]
def t2552 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c2849 : Cut := ⟨2849,[(14148475504056880,16506554754733027),(431528502873734856,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f2849 : AnnotatedLeaf := [⟨⟨34140815421115465,[4, 12, 0, 2, 1, 11]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨37916778616812470,[4, 12, 0, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t2849 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c2871 : Cut := ⟨2871,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,14148475504056880),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f2871 : AnnotatedLeaf := [⟨⟨23923807136829721,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨48133786901098214,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t2871 : CornerProof.Search := (.branch (0,1) (.branch (1,0) .done .done) .done)
def cuts : List Cut := [c34238,c34759,c34822,c35040,c2475,c2552,c2849,c2871]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34238,t34238,c34238.box),(f34759,t34759,c34759.box),(f34822,t34822,c34822.box),(f35040,t35040,c35040.box),(f2475,t2475,c2475.box),(f2552,t2552,c2552.box),(f2849,t2849,c2849.box),(f2871,t2871,c2871.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34238 : FifthStrict.CornerKernel.rawCheck f34238 t34238 c34238.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34238 : StrictCut c34238 := physical c34238 f34238 t34238 check34238
theorem check34759 : FifthStrict.CornerKernel.rawCheck f34759 t34759 c34759.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34759 : StrictCut c34759 := physical c34759 f34759 t34759 check34759
theorem check34822 : FifthStrict.CornerKernel.rawCheck f34822 t34822 c34822.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34822 : StrictCut c34822 := physical c34822 f34822 t34822 check34822
theorem check35040 : FifthStrict.CornerKernel.rawCheck f35040 t35040 c35040.box = true := check_of_batch batchCheckOK 3 rfl
theorem area35040 : StrictCut c35040 := physical c35040 f35040 t35040 check35040
theorem check2475 : FifthStrict.CornerKernel.rawCheck f2475 t2475 c2475.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2475 : StrictCut c2475 := physical c2475 f2475 t2475 check2475
theorem check2552 : FifthStrict.CornerKernel.rawCheck f2552 t2552 c2552.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2552 : StrictCut c2552 := physical c2552 f2552 t2552 check2552
theorem check2849 : FifthStrict.CornerKernel.rawCheck f2849 t2849 c2849.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2849 : StrictCut c2849 := physical c2849 f2849 t2849 check2849
theorem check2871 : FifthStrict.CornerKernel.rawCheck f2871 t2871 c2871.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2871 : StrictCut c2871 := physical c2871 f2871 t2871 check2871
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34238
  · exact area34759
  · exact area34822
  · exact area35040
  · exact area2475
  · exact area2552
  · exact area2849
  · exact area2871
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0228
