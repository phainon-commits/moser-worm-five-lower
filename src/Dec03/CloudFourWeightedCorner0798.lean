import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0798
def c12723 : Cut := ⟨12723,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-1076360310941549,0)]⟩
def f12723 : AnnotatedLeaf := [⟨⟨41708213442640546,[0, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨30349380595287389,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t12723 : CornerProof.Search := (.branch (0,0) .done (.branch (2,0) (.branch (1,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done) .done))
def c12859 : Cut := ⟨12859,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,14148475504056880),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f12859 : AnnotatedLeaf := [⟨⟨63950473540189293,[2, 7, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨8107120497738642,[4, 0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t12859 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (0,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done) .done))
def c13061 : Cut := ⟨13061,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8610882487532389,-8072702332061615),(-10878787173485114,-9518938776799475),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f13061 : AnnotatedLeaf := [⟨⟨52216623141618828,[6, 2, 1, 3, 12, 0, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19840970896309107,[6, 2, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t13061 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done (.branch (0,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)) .done)
def c13342 : Cut := ⟨13342,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-2719696793371279,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f13342 : AnnotatedLeaf := [⟨⟨35648864275142144,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨36408729762785791,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩]
def t13342 : CornerProof.Search := (.branch (2,1) .done (.branch (0,0) .done (.branch (1,1) .done (.branch (1,0) (.branch (0,3) .done .done) .done))))
def c15328 : Cut := ⟨15328,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f15328 : AnnotatedLeaf := [⟨⟨13718383984283019,[0, 6, 2, 10, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨58339210053644916,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩]
def t15328 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,0) .done .done) .done))))
def c16101 : Cut := ⟨16101,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8072702332061615,-7534522176590841),(-13938446066027803,-13598483966856393),(-9149062643003164,-9014517604135471),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f16101 : AnnotatedLeaf := [⟨⟨30185655797685240,[2, 1, 11, 3, 8, 5, 4, 0, 9, 6]⟩,.terminal⟩,⟨⟨41871938240242695,[2, 10, 1, 3, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t16101 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (0,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done) .done))
def c16309 : Cut := ⟨16309,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16309 : AnnotatedLeaf := [⟨⟨24733798913305101,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨47323795124622834,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t16309 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (1,0) .done (.branch (2,3) .done (.branch (0,0) .done .done)))))
def c16325 : Cut := ⟨16325,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,4759469388399736),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16325 : AnnotatedLeaf := [⟨⟨17631118546301910,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨54426475491626025,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t16325 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,0) .done (.branch (1,0) .done (.branch (0,0) .done .done)))) .done)
def cuts : List Cut := [c12723,c12859,c13061,c13342,c15328,c16101,c16309,c16325]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12723,t12723,c12723.box),(f12859,t12859,c12859.box),(f13061,t13061,c13061.box),(f13342,t13342,c13342.box),(f15328,t15328,c15328.box),(f16101,t16101,c16101.box),(f16309,t16309,c16309.box),(f16325,t16325,c16325.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12723 : FifthStrict.CornerKernel.rawCheck f12723 t12723 c12723.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12723 : StrictCut c12723 := physical c12723 f12723 t12723 check12723
theorem check12859 : FifthStrict.CornerKernel.rawCheck f12859 t12859 c12859.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12859 : StrictCut c12859 := physical c12859 f12859 t12859 check12859
theorem check13061 : FifthStrict.CornerKernel.rawCheck f13061 t13061 c13061.box = true := check_of_batch batchCheckOK 2 rfl
theorem area13061 : StrictCut c13061 := physical c13061 f13061 t13061 check13061
theorem check13342 : FifthStrict.CornerKernel.rawCheck f13342 t13342 c13342.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13342 : StrictCut c13342 := physical c13342 f13342 t13342 check13342
theorem check15328 : FifthStrict.CornerKernel.rawCheck f15328 t15328 c15328.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15328 : StrictCut c15328 := physical c15328 f15328 t15328 check15328
theorem check16101 : FifthStrict.CornerKernel.rawCheck f16101 t16101 c16101.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16101 : StrictCut c16101 := physical c16101 f16101 t16101 check16101
theorem check16309 : FifthStrict.CornerKernel.rawCheck f16309 t16309 c16309.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16309 : StrictCut c16309 := physical c16309 f16309 t16309 check16309
theorem check16325 : FifthStrict.CornerKernel.rawCheck f16325 t16325 c16325.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16325 : StrictCut c16325 := physical c16325 f16325 t16325 check16325
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12723
  · exact area12859
  · exact area13061
  · exact area13342
  · exact area15328
  · exact area16101
  · exact area16309
  · exact area16325
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0798
