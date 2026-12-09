import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0911
def c16862 : Cut := ⟨16862,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,1768559438007110),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]⟩
def f16862 : AnnotatedLeaf := [⟨⟨42386103545175667,[4, 0, 6, 2, 1, 11, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29671490492752268,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t16862 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (2,3) (.branch (1,3) (.branch (0,0) (.branch (2,0) .done .done) .done) .done) .done)) .done)
def c17148 : Cut := ⟨17148,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f17148 : AnnotatedLeaf := [⟨⟨66311699007374222,[7, 12, 0, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5745895030553713,[7, 0, 2, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩]
def t17148 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done (.branch (2,0) .done .done))) .done) .done))
def c18108 : Cut := ⟨18108,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f18108 : AnnotatedLeaf := [⟨⟨39634254941575041,[4, 7, 0, 9, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32423339096352894,[9, 2, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩]
def t18108 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done (.branch (1,3) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)) .done))
def c18454 : Cut := ⟨18454,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f18454 : AnnotatedLeaf := [⟨⟨50528794697750380,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21528799340177555,[2, 7, 1, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t18454 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (1,3) (.branch (2,1) (.branch (2,0) .done .done) .done) .done)) .done))
def c18544 : Cut := ⟨18544,[(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(19037877553598947,21757574346970226),(-10891704217792353,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]⟩
def f18544 : AnnotatedLeaf := [⟨⟨12483131346225881,[0, 9, 6, 2, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨59574462691702054,[2, 7, 1, 5, 0, 9, 6]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩]
def t18544 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) .done (.branch (2,0) .done (.branch (1,1) (.branch (2,3) (.branch (1,3) .done .done) .done) .done))))
def c19683 : Cut := ⟨19683,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f19683 : AnnotatedLeaf := [⟨⟨44742605276783439,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27314988761144496,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t19683 : CornerProof.Search := (.branch (0,1) (.branch (2,3) (.branch (1,1) .done (.branch (2,1) (.branch (2,0) (.branch (0,3) .done .done) .done) .done)) .done) .done)
def c20132 : Cut := ⟨20132,[(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f20132 : AnnotatedLeaf := [⟨⟨5744538402230761,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨66313055635697174,[0, 2, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t20132 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (2,0) .done (.branch (0,1) .done (.branch (0,3) (.branch (2,1) .done .done) .done)))) .done)
def c20497 : Cut := ⟨20497,[(70742377520284405,75458536021636699),(318340698841279812,321877817717294032),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f20497 : AnnotatedLeaf := [⟨⟨2978649952892597,[0, 9, 6, 2, 3, 5, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨69078944085035338,[2, 7, 10, 3, 5, 0, 9, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t20497 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (2,0) (.branch (0,3) (.branch (1,1) (.branch (0,1) .done .done) .done) .done) .done) .done))
def cuts : List Cut := [c16862,c17148,c18108,c18454,c18544,c19683,c20132,c20497]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16862,t16862,c16862.box),(f17148,t17148,c17148.box),(f18108,t18108,c18108.box),(f18454,t18454,c18454.box),(f18544,t18544,c18544.box),(f19683,t19683,c19683.box),(f20132,t20132,c20132.box),(f20497,t20497,c20497.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16862 : FifthStrict.CornerKernel.rawCheck f16862 t16862 c16862.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16862 : StrictCut c16862 := physical c16862 f16862 t16862 check16862
theorem check17148 : FifthStrict.CornerKernel.rawCheck f17148 t17148 c17148.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17148 : StrictCut c17148 := physical c17148 f17148 t17148 check17148
theorem check18108 : FifthStrict.CornerKernel.rawCheck f18108 t18108 c18108.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18108 : StrictCut c18108 := physical c18108 f18108 t18108 check18108
theorem check18454 : FifthStrict.CornerKernel.rawCheck f18454 t18454 c18454.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18454 : StrictCut c18454 := physical c18454 f18454 t18454 check18454
theorem check18544 : FifthStrict.CornerKernel.rawCheck f18544 t18544 c18544.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18544 : StrictCut c18544 := physical c18544 f18544 t18544 check18544
theorem check19683 : FifthStrict.CornerKernel.rawCheck f19683 t19683 c19683.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19683 : StrictCut c19683 := physical c19683 f19683 t19683 check19683
theorem check20132 : FifthStrict.CornerKernel.rawCheck f20132 t20132 c20132.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20132 : StrictCut c20132 := physical c20132 f20132 t20132 check20132
theorem check20497 : FifthStrict.CornerKernel.rawCheck f20497 t20497 c20497.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20497 : StrictCut c20497 := physical c20497 f20497 t20497 check20497
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16862
  · exact area17148
  · exact area18108
  · exact area18454
  · exact area18544
  · exact area19683
  · exact area20132
  · exact area20497
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0911
