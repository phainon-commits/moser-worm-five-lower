import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0690
def c31720 : Cut := ⟨31720,[(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,10611356628042660),(-13598483966856393,-12918559768513574),(-8449396375261810,-8072702332061615),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f31720 : AnnotatedLeaf := [⟨⟨6035623123797503,[0, 9, 6, 2, 1, 11, 8, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨26714789787406781,[0, 9, 6, 2, 1, 8, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨39307181126723650,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31720 : CornerProof.Search := (.branch (1,1) (.branch (2,0) .done (.branch (1,3) (.branch (1,0) .done .done) .done)) .done)
def c31746 : Cut := ⟨31746,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-8159090380113836,-2719696793371279),(-12916323731298583,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f31746 : AnnotatedLeaf := [⟨⟨12781932211134986,[0, 2, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨28244889418130570,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31030772408662378,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 1 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal)))⟩]
def t31746 : CornerProof.Search := (.branch (2,0) (.branch (0,1) .done (.branch (0,3) .done (.branch (1,1) .done .done))) .done)
def c31832 : Cut := ⟨31832,[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,679924198342819),(-4305441243766195,0)]⟩
def f31832 : AnnotatedLeaf := [⟨⟨14517935408015838,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28107671078552867,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29431987551359230,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t31832 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (1,3) .done (.branch (2,1) .done .done)) .done) .done)
def c31854 : Cut := ⟨31854,[(66026219018932111,70742377520284405),(350174768725407793,351943328163414903),(3537118876014220,10611356628042660),(0,1359848396685639),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]⟩
def f31854 : AnnotatedLeaf := [⟨⟨5726272883006,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨34783708735493434,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨37268159029551495,[0, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t31854 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done))
def c31959 : Cut := ⟨31959,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(2719696793371278,3399620991714097),(-10225422953944712,-9687242798473938),(-2039772595028460,-1699810495857050),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f31959 : AnnotatedLeaf := [⟨⟨28989043179739812,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12604864941190398,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30463685916997725,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31959 : CornerProof.Search := (.branch (0,0) (.branch (2,1) .done (.branch (1,0) .done (.branch (2,0) .done .done))) .done)
def c32012 : Cut := ⟨32012,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,8842797190035550),(8159090380113834,10878787173485113),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f32012 : AnnotatedLeaf := [⟨⟨17973347586388952,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨30484962074558928,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23599284376980055,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32012 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (2,3) (.branch (2,0) .done .done) .done)) .done)
def c32030 : Cut := ⟨32030,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12817332449761158,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]⟩
def f32030 : AnnotatedLeaf := [⟨⟨43861276165783817,[0, 9, 6, 2, 7, 10, 3, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨8605111115200625,[0, 9, 2, 7, 10, 3, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19591206756943492,[0, 6, 2, 7, 10, 3, 1, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t32030 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (1,1) .done (.branch (2,3) .done .done))))
def c32103 : Cut := ⟨32103,[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-14026196588075291,-9758603595577518),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]⟩
def f32103 : AnnotatedLeaf := [⟨⟨13041044041478377,[4, 9, 2, 1, 7]⟩,.terminal⟩,⟨⟨14294149669034353,[4, 9, 5, 6, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨44722400327415204,[5, 6, 10, 1, 7, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t32103 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done))
def cuts : List Cut := [c31720,c31746,c31832,c31854,c31959,c32012,c32030,c32103]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31720,t31720,c31720.box),(f31746,t31746,c31746.box),(f31832,t31832,c31832.box),(f31854,t31854,c31854.box),(f31959,t31959,c31959.box),(f32012,t32012,c32012.box),(f32030,t32030,c32030.box),(f32103,t32103,c32103.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31720 : FifthStrict.CornerKernel.rawCheck f31720 t31720 c31720.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31720 : StrictCut c31720 := physical c31720 f31720 t31720 check31720
theorem check31746 : FifthStrict.CornerKernel.rawCheck f31746 t31746 c31746.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31746 : StrictCut c31746 := physical c31746 f31746 t31746 check31746
theorem check31832 : FifthStrict.CornerKernel.rawCheck f31832 t31832 c31832.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31832 : StrictCut c31832 := physical c31832 f31832 t31832 check31832
theorem check31854 : FifthStrict.CornerKernel.rawCheck f31854 t31854 c31854.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31854 : StrictCut c31854 := physical c31854 f31854 t31854 check31854
theorem check31959 : FifthStrict.CornerKernel.rawCheck f31959 t31959 c31959.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31959 : StrictCut c31959 := physical c31959 f31959 t31959 check31959
theorem check32012 : FifthStrict.CornerKernel.rawCheck f32012 t32012 c32012.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32012 : StrictCut c32012 := physical c32012 f32012 t32012 check32012
theorem check32030 : FifthStrict.CornerKernel.rawCheck f32030 t32030 c32030.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32030 : StrictCut c32030 := physical c32030 f32030 t32030 check32030
theorem check32103 : FifthStrict.CornerKernel.rawCheck f32103 t32103 c32103.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32103 : StrictCut c32103 := physical c32103 f32103 t32103 check32103
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31720
  · exact area31746
  · exact area31832
  · exact area31854
  · exact area31959
  · exact area32012
  · exact area32030
  · exact area32103
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0690
