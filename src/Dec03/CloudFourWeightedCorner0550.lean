import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0550
def c28693 : Cut := ⟨28693,[(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,0)]⟩
def f28693 : AnnotatedLeaf := [⟨⟨866665506531774,[0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨42740949581748374,[0, 2, 7, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23839610720500164,[4, 9, 6, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4610368229147622,[4, 9, 2, 7, 10, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t28693 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c28706 : Cut := ⟨28706,[(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(3537118876014220,10611356628042660),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-8159090380113836,-5439393586742557),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,0)]⟩
def f28706 : AnnotatedLeaf := [⟨⟨28755878928721509,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15526203526376960,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨26016490308109139,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨1759021274720327,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t28706 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)
def c28772 : Cut := ⟨28772,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,14148475504056880),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f28772 : AnnotatedLeaf := [⟨⟨24399157033467094,[0, 6, 2, 7, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨34198725947715927,[0, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1159343277387507,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨12300367779357406,[2, 7, 1, 5, 0, 6]⟩,(.rotate 3 .terminal)⟩]
def t28772 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (1,3) .done .done)))
def c28778 : Cut := ⟨28778,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,10611356628042660),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]⟩
def f28778 : AnnotatedLeaf := [⟨⟨18759616705870353,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13672804817865456,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18396254974891838,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21228917539300286,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t28778 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (1,0) .done .done)) .done)
def c28863 : Cut := ⟨28863,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f28863 : AnnotatedLeaf := [⟨⟨12695610023723716,[0, 9, 6, 2, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨5654920300468196,[0, 6, 2, 7, 10, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨18074415639844144,[0, 9, 6, 2, 7, 1, 3, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨35632648073891878,[0, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t28863 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)
def c28899 : Cut := ⟨28899,[(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,10611356628042660),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f28899 : AnnotatedLeaf := [⟨⟨24342685616792073,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10604053750553403,[0, 9, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨34186667219282201,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2924187451300257,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t28899 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (1,1) .done .done) .done))
def c28986 : Cut := ⟨28986,[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f28986 : AnnotatedLeaf := [⟨⟨23920615129529029,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20910860507363643,[0, 9, 5, 1, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26173359041811362,[0, 9, 5, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨1052759359223900,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t28986 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) .done (.branch (0,0) .done .done)))
def c29110 : Cut := ⟨29110,[(0,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,6458161865649291)]⟩
def f29110 : AnnotatedLeaf := [⟨⟨21252897030812313,[4, 7, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨35693288321962973,[0, 8, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9178316522151403,[4, 7, 0, 8, 3, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5933092163001245,[0, 8, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t29110 : CornerProof.Search := (.branch (2,0) (.branch (1,3) (.branch (1,1) .done .done) .done) .done)
def cuts : List Cut := [c28693,c28706,c28772,c28778,c28863,c28899,c28986,c29110]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28693,t28693,c28693.box),(f28706,t28706,c28706.box),(f28772,t28772,c28772.box),(f28778,t28778,c28778.box),(f28863,t28863,c28863.box),(f28899,t28899,c28899.box),(f28986,t28986,c28986.box),(f29110,t29110,c29110.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28693 : FifthStrict.CornerKernel.rawCheck f28693 t28693 c28693.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28693 : StrictCut c28693 := physical c28693 f28693 t28693 check28693
theorem check28706 : FifthStrict.CornerKernel.rawCheck f28706 t28706 c28706.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28706 : StrictCut c28706 := physical c28706 f28706 t28706 check28706
theorem check28772 : FifthStrict.CornerKernel.rawCheck f28772 t28772 c28772.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28772 : StrictCut c28772 := physical c28772 f28772 t28772 check28772
theorem check28778 : FifthStrict.CornerKernel.rawCheck f28778 t28778 c28778.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28778 : StrictCut c28778 := physical c28778 f28778 t28778 check28778
theorem check28863 : FifthStrict.CornerKernel.rawCheck f28863 t28863 c28863.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28863 : StrictCut c28863 := physical c28863 f28863 t28863 check28863
theorem check28899 : FifthStrict.CornerKernel.rawCheck f28899 t28899 c28899.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28899 : StrictCut c28899 := physical c28899 f28899 t28899 check28899
theorem check28986 : FifthStrict.CornerKernel.rawCheck f28986 t28986 c28986.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28986 : StrictCut c28986 := physical c28986 f28986 t28986 check28986
theorem check29110 : FifthStrict.CornerKernel.rawCheck f29110 t29110 c29110.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29110 : StrictCut c29110 := physical c29110 f29110 t29110 check29110
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28693
  · exact area28706
  · exact area28772
  · exact area28778
  · exact area28863
  · exact area28899
  · exact area28986
  · exact area29110
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0550
