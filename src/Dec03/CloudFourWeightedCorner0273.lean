import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0273
def c15565 : Cut := ⟨15565,[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8879972565267777,-8610882487532389),(4589488338814031,4759469388399736),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f15565 : AnnotatedLeaf := [⟨⟨3802634377381420,[0, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16716661272870044,[0, 8, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨51538298387676470,[5, 10, 1, 7, 0, 9, 8]⟩,(.rotate 3 .terminal)⟩]
def t15565 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done .done))
def c15673 : Cut := ⟨15673,[(9432317002704587,14148475504056880),(136179076726547474,137063356445551029),(3537118876014220,7074237752028440),(0,1359848396685639),(4305441243766194,4574531321501581),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f15673 : AnnotatedLeaf := [⟨⟨11349606953300509,[0, 9, 8, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17438223393481326,[0, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨43269763691146099,[0, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t15673 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c15946 : Cut := ⟨15946,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-587553298329622),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15946 : AnnotatedLeaf := [⟨⟨20456461191621148,[0, 6, 2, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨45826312318014001,[0, 2, 7, 1, 3, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5774820528292786,[0, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t15946 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done .done) .done)
def c15972 : Cut := ⟨15972,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f15972 : AnnotatedLeaf := [⟨⟨41605953412464778,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6489907126933076,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23961733498530080,[0, 9, 2, 10, 11, 5]⟩,(.rotate 3 .terminal)⟩]
def t15972 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c16235 : Cut := ⟨16235,[(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f16235 : AnnotatedLeaf := [⟨⟨23315225294147236,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15291327490446019,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨33451041253334680,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t16235 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done .done) .done)
def c16346 : Cut := ⟨16346,[(56593902016227524,58951981266903670),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f16346 : AnnotatedLeaf := [⟨⟨15696514171901394,[0, 2, 1, 7]⟩,.terminal⟩,⟨⟨32235106718384910,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨24125973147641631,[0, 2, 1, 4]⟩,.terminal⟩]
def t16346 : CornerProof.Search := (.branch (1,1) (.branch (0,0) .done .done) .done)
def c16375 : Cut := ⟨16375,[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10600950384697433,-8610882487532389),(12918559768513571,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f16375 : AnnotatedLeaf := [⟨⟨31262989710042825,[0, 9, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨23643474224570447,[0, 9, 6, 2, 7, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨17151130103314663,[0, 6, 2, 7, 10, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t16375 : CornerProof.Search := (.branch (2,3) (.branch (0,1) .done .done) .done)
def c16393 : Cut := ⟨16393,[(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(9149062643003162,9687242798473936),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f16393 : AnnotatedLeaf := [⟨⟨8970977271312412,[4, 7, 0, 2, 8, 5, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨56409814578602213,[4, 7, 12, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6676802188013309,[9, 10, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩]
def t16393 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def cuts : List Cut := [c15565,c15673,c15946,c15972,c16235,c16346,c16375,c16393]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15565,t15565,c15565.box),(f15673,t15673,c15673.box),(f15946,t15946,c15946.box),(f15972,t15972,c15972.box),(f16235,t16235,c16235.box),(f16346,t16346,c16346.box),(f16375,t16375,c16375.box),(f16393,t16393,c16393.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15565 : FifthStrict.CornerKernel.rawCheck f15565 t15565 c15565.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15565 : StrictCut c15565 := physical c15565 f15565 t15565 check15565
theorem check15673 : FifthStrict.CornerKernel.rawCheck f15673 t15673 c15673.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15673 : StrictCut c15673 := physical c15673 f15673 t15673 check15673
theorem check15946 : FifthStrict.CornerKernel.rawCheck f15946 t15946 c15946.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15946 : StrictCut c15946 := physical c15946 f15946 t15946 check15946
theorem check15972 : FifthStrict.CornerKernel.rawCheck f15972 t15972 c15972.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15972 : StrictCut c15972 := physical c15972 f15972 t15972 check15972
theorem check16235 : FifthStrict.CornerKernel.rawCheck f16235 t16235 c16235.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16235 : StrictCut c16235 := physical c16235 f16235 t16235 check16235
theorem check16346 : FifthStrict.CornerKernel.rawCheck f16346 t16346 c16346.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16346 : StrictCut c16346 := physical c16346 f16346 t16346 check16346
theorem check16375 : FifthStrict.CornerKernel.rawCheck f16375 t16375 c16375.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16375 : StrictCut c16375 := physical c16375 f16375 t16375 check16375
theorem check16393 : FifthStrict.CornerKernel.rawCheck f16393 t16393 c16393.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16393 : StrictCut c16393 := physical c16393 f16393 t16393 check16393
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15565
  · exact area15673
  · exact area15946
  · exact area15972
  · exact area16235
  · exact area16346
  · exact area16375
  · exact area16393
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0273
