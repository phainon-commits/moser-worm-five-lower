import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0920
def c12968 : Cut := ⟨12968,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098)]⟩
def f12968 : AnnotatedLeaf := [⟨⟨33626786194546823,[2, 7, 10, 1, 11, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15847326840960025,[0, 9, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22583481002421086,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t12968 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (0,1) (.branch (1,1) (.branch (2,0) (.branch (0,0) .done .done) .done) .done) .done) .done))
def c15286 : Cut := ⟨15286,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f15286 : AnnotatedLeaf := [⟨⟨7382199916784440,[0, 2, 10, 3, 5]⟩,.terminal⟩,⟨⟨12197573586237036,[0, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨52477820534906459,[0, 9, 6, 2, 10, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t15286 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (0,0) (.branch (1,0) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done) .done))
def c15428 : Cut := ⟨15428,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f15428 : AnnotatedLeaf := [⟨⟨28909218713813318,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1092347873445931,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨42056027450668685,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t15428 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (1,3) (.branch (2,0) (.branch (0,3) .done .done) .done) .done)) .done))
def c15453 : Cut := ⟨15453,[(11790396253380733,14148475504056880),(431528502873734856,452751216129820178),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f15453 : AnnotatedLeaf := [⟨⟨24088207186145600,[8, 12, 9, 2, 6, 1, 11, 7]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16781201746640341,[8, 9, 2, 10, 1, 7]⟩,(.cut 0 2 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31188185105141993,[9, 6, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t15453 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (1,3) .done (.branch (1,2) (.branch (1,1) (.branch (2,3) .done .done) .done) .done))) .done)
def c15460 : Cut := ⟨15460,[(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f15460 : AnnotatedLeaf := [⟨⟨19532678729695834,[0, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨20044221786212629,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32480693522019471,[0, 9, 6, 2, 7, 3, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t15460 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (1,0) (.branch (1,3) (.branch (2,0) .done (.branch (1,1) .done .done)) .done) .done)))
def c15641 : Cut := ⟨15641,[(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f15641 : AnnotatedLeaf := [⟨⟨29263005143465697,[0, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨12450586966224215,[0, 2, 8, 5, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩,⟨⟨30344001928238022,[0, 2, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩]
def t15641 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (2,3) .done (.branch (0,3) .done (.branch (1,3) (.branch (0,1) .done .done) .done)))) .done)
def c16545 : Cut := ⟨16545,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f16545 : AnnotatedLeaf := [⟨⟨23672626469689303,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19684570320795348,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28700397247443283,[2, 7, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t16545 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (2,0) (.branch (2,3) .done (.branch (2,1) (.branch (1,1) .done .done) .done)) .done)))
def c17140 : Cut := ⟨17140,[(1179039625338073,2358079250676146),(124683440379501259,125567720098504814),(3537118876014220,14148475504056880),(-13598483966856393,-12918559768513574),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(1076360310941548,4305441243766194)]⟩
def f17140 : AnnotatedLeaf := [⟨⟨1485897629043478,[7, 0, 2, 8, 10, 1, 4]⟩,.terminal⟩,⟨⟨5830475513859492,[0, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨64741220895024964,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t17140 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done (.branch (2,2) (.branch (0,0) .done .done) .done)) .done)) .done)
def cuts : List Cut := [c12968,c15286,c15428,c15453,c15460,c15641,c16545,c17140]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12968,t12968,c12968.box),(f15286,t15286,c15286.box),(f15428,t15428,c15428.box),(f15453,t15453,c15453.box),(f15460,t15460,c15460.box),(f15641,t15641,c15641.box),(f16545,t16545,c16545.box),(f17140,t17140,c17140.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12968 : FifthStrict.CornerKernel.rawCheck f12968 t12968 c12968.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12968 : StrictCut c12968 := physical c12968 f12968 t12968 check12968
theorem check15286 : FifthStrict.CornerKernel.rawCheck f15286 t15286 c15286.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15286 : StrictCut c15286 := physical c15286 f15286 t15286 check15286
theorem check15428 : FifthStrict.CornerKernel.rawCheck f15428 t15428 c15428.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15428 : StrictCut c15428 := physical c15428 f15428 t15428 check15428
theorem check15453 : FifthStrict.CornerKernel.rawCheck f15453 t15453 c15453.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15453 : StrictCut c15453 := physical c15453 f15453 t15453 check15453
theorem check15460 : FifthStrict.CornerKernel.rawCheck f15460 t15460 c15460.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15460 : StrictCut c15460 := physical c15460 f15460 t15460 check15460
theorem check15641 : FifthStrict.CornerKernel.rawCheck f15641 t15641 c15641.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15641 : StrictCut c15641 := physical c15641 f15641 t15641 check15641
theorem check16545 : FifthStrict.CornerKernel.rawCheck f16545 t16545 c16545.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16545 : StrictCut c16545 := physical c16545 f16545 t16545 check16545
theorem check17140 : FifthStrict.CornerKernel.rawCheck f17140 t17140 c17140.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17140 : StrictCut c17140 := physical c17140 f17140 t17140 check17140
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12968
  · exact area15286
  · exact area15428
  · exact area15453
  · exact area15460
  · exact area15641
  · exact area16545
  · exact area17140
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0920
