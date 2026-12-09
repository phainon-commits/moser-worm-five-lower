import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0261
def c6509 : Cut := ⟨6509,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6509 : AnnotatedLeaf := [⟨⟨59718290094086627,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4894860036253004,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7444443907588304,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6509 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def c6547 : Cut := ⟨6547,[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6547 : AnnotatedLeaf := [⟨⟨3187728376642971,[7, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17872471422306683,[9, 8, 5, 10, 1, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨50997394238978280,[7, 0, 2, 5, 10, 1, 6, 4]⟩,.terminal⟩]
def t6547 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c6581 : Cut := ⟨6581,[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,14864291979146968),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6581 : AnnotatedLeaf := [⟨⟨24373406459604107,[9, 2, 1, 11, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19380326945808558,[0, 2, 10, 1, 6, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28303860632515270,[9, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t6581 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done .done))
def c6817 : Cut := ⟨6817,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-7479166181771017),(-8610882487532389,-7534522176590841),(-9518938776799475,-8839014578456656),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f6817 : AnnotatedLeaf := [⟨⟨26855631543100682,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20682816236632111,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) .terminal))⟩,⟨⟨24519146258195142,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t6817 : CornerProof.Search := (.branch (0,3) (.branch (1,1) .done .done) .done)
def c6823 : Cut := ⟨6823,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-7479166181771017),(-8610882487532389,-6458161865649292),(-9518938776799475,-8839014578456656),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f6823 : AnnotatedLeaf := [⟨⟨26855631543100682,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩,⟨⟨20682816236632111,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨24519146258195142,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t6823 : CornerProof.Search := (.branch (0,3) (.branch (1,1) .done .done) .done)
def c6910 : Cut := ⟨6910,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6910 : AnnotatedLeaf := [⟨⟨24125316558844757,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨24587521709177731,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23344755769905446,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6910 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done .done))
def c7085 : Cut := ⟨7085,[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f7085 : AnnotatedLeaf := [⟨⟨9876928866344041,[4, 0, 2, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22588344723319977,[4, 0, 2, 6, 10, 1]⟩,.terminal⟩,⟨⟨39592320448263917,[8, 0, 2, 6, 1, 11, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t7085 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c7086 : Cut := ⟨7086,[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,7074237752028440),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f7086 : AnnotatedLeaf := [⟨⟨15984163619729971,[8, 9, 2, 10, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11226061830421879,[9, 0, 2, 1, 11, 7, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨44847368587776084,[9, 0, 2, 6, 1, 4, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩]
def t7086 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done .done))
def cuts : List Cut := [c6509,c6547,c6581,c6817,c6823,c6910,c7085,c7086]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6509,t6509,c6509.box),(f6547,t6547,c6547.box),(f6581,t6581,c6581.box),(f6817,t6817,c6817.box),(f6823,t6823,c6823.box),(f6910,t6910,c6910.box),(f7085,t7085,c7085.box),(f7086,t7086,c7086.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6509 : FifthStrict.CornerKernel.rawCheck f6509 t6509 c6509.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6509 : StrictCut c6509 := physical c6509 f6509 t6509 check6509
theorem check6547 : FifthStrict.CornerKernel.rawCheck f6547 t6547 c6547.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6547 : StrictCut c6547 := physical c6547 f6547 t6547 check6547
theorem check6581 : FifthStrict.CornerKernel.rawCheck f6581 t6581 c6581.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6581 : StrictCut c6581 := physical c6581 f6581 t6581 check6581
theorem check6817 : FifthStrict.CornerKernel.rawCheck f6817 t6817 c6817.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6817 : StrictCut c6817 := physical c6817 f6817 t6817 check6817
theorem check6823 : FifthStrict.CornerKernel.rawCheck f6823 t6823 c6823.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6823 : StrictCut c6823 := physical c6823 f6823 t6823 check6823
theorem check6910 : FifthStrict.CornerKernel.rawCheck f6910 t6910 c6910.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6910 : StrictCut c6910 := physical c6910 f6910 t6910 check6910
theorem check7085 : FifthStrict.CornerKernel.rawCheck f7085 t7085 c7085.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7085 : StrictCut c7085 := physical c7085 f7085 t7085 check7085
theorem check7086 : FifthStrict.CornerKernel.rawCheck f7086 t7086 c7086.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7086 : StrictCut c7086 := physical c7086 f7086 t7086 check7086
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6509
  · exact area6547
  · exact area6581
  · exact area6817
  · exact area6823
  · exact area6910
  · exact area7085
  · exact area7086
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0261
